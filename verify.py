"""Replay the modular A397260 proof from plain Lean source, with fresh local object files."""
import argparse
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "Proof"
REPORTS = {
    "FullProof": "'OMA.S_oeis_a397260.verified_all' depends on axioms: [propext, Classical.choice, Quot.sound]",
    "CertificateBridge": "'RecordPacking.Certified.checked_steps' depends on axioms: [propext, Classical.choice, Quot.sound]",
    "Assembled": "'OMA.R_oeis_a397260_R2.assembled' depends on axioms: [propext, Classical.choice, Quot.sound]",
}

def verify_sources():
    entries = (ROOT/"SHA256SUMS").read_text(encoding="utf-8").splitlines()
    for line in entries:
        digest, name = line.split("  ",1)
        file = (ROOT/name).resolve()
        if ROOT not in file.parents or sha256(file.read_bytes()).hexdigest()!=digest:
            raise SystemExit("Digest mismatch for "+name)
    print("Verified",len(entries),"file hashes.")
    order = []
    done = set()
    def visit(name):
        if name in done: return
        if not re.fullmatch(r"[a-zA-Z0-9_]+",name): raise ValueError(name)
        done.add(name)
        body = (SRC/(name+".lean")).read_text(encoding="utf-8")
        for imp in re.findall(r"^import (\S+)",body,re.M):
            if not imp.startswith("Mathlib."): visit(imp)
        if re.search(r"\b(?:sorry|admit|native_decide|axiom|unsafe)\b",body):
            raise SystemExit("Unexpected proof directive in "+name)
        order.append(name)
    visit("TwoFamilies")
    visit("FullProof")
    visit("Assembled")
    if done != {p.stem for p in SRC.glob("*.lean")}:
        raise SystemExit("The local source tree and import graph disagree.")
    print("Found",len(order),"Lean modules.")
    return order

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-sources",action="store_true",help="only check integrity and import coverage")
    parser.add_argument("--lean",default="lean")
    args = parser.parse_args()
    order = verify_sources()
    if args.check_sources: return
    version = subprocess.check_output([args.lean,"--version"],text=True)
    print(version.strip())
    if "4.33.1" not in version: raise SystemExit("Use Lean 4.33.1 with the pinned Mathlib.")
    env = os.environ.copy()
    paths = [str(Path(d).resolve()) for d in env.get("LEAN_PATH","").split(os.pathsep) if d]
    with tempfile.TemporaryDirectory(prefix="a397260-") as build:
        env["LEAN_PATH"] = os.pathsep.join([build]+paths)
        for i,name in enumerate(order,1):
            print(f"[{i}/{len(order)}] {name}",flush=True)
            run = subprocess.run([args.lean,"-j1","-o",str(Path(build)/(name+".olean")),name+".lean"],
                cwd=SRC,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                encoding="utf-8",errors="replace")
            if run.returncode or "sorryAx" in run.stdout:
                print(run.stdout)
                raise SystemExit("Lean failed on "+name)
            if name in REPORTS:
                print(run.stdout)
                if REPORTS[name] not in run.stdout: raise SystemExit("Unexpected final axiom report")
    print("Lean verified all five families and their four-part reduction.")

if __name__=="__main__":
    main()
