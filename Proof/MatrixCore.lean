import AuditAll
namespace RecordPacking.Matrix
open Finset OMA.S_oeis_a397260
open Simd

noncomputable def first (p : ℕ) :=
  let t := (p+1)*1000000-1
  iter (step t (1000+index)) pick 14 (t*ones) ones 0

noncomputable def gather (p n : ℕ) :=
  Nat.rec (motive:=fun _ => ℕ) (first p)
    (fun a z => z + direct p (a+1)) n

def weights (i r : ℕ) := Strips.coeff (Grid.vec i) r

def bank (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => bank i n + ((weights i n) <<< (88*n))

def read (x i : ℕ) := (x >>> (88*i)) % base
def scores (x : ℕ) :=
  Strips.total (fun i => if i < 1000 then read x i * bank (i%100) 100 else 0) 0 10

def cap (t : ℕ) := t * (((1:ℕ) <<< 8800)-1)/(base-1)
def flags (x t : ℕ) :=
  (scores x + cap (H-t)) &&& cap H
#print axioms gather
#print axioms bank
end RecordPacking.Matrix
