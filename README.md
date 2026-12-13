# Five families of strict records in OEIS A397260

[The final Lean theorem](Proof/FullProof.lean) · [Definitions](Proof/Records.lean) · [Axiom report](audit.txt) · [Rebuild script](verify.py)

## The problem

Give each positive integer a score. For each of its positive divisors, multiply the decimal digits together. Add the products. For example, 18 has divisors 1, 2, 3, 6, 9 and 18. Its score is $1+2+3+6+9+8=29$. A strict record must beat every earlier positive integer, including the previous record.

This repository proves the five assertions in [Left to Solve’s registered version of A397260](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a397260.lean). Each entry in the first column is a strict record for every exponent in the second column.

| Record | Integer exponents |
|---|---|
| $8\cdot 10^k-2$ | $k\ge 0$ |
| $16\cdot 10^k-4$ | $k\ge 0$ |
| $10^k-4$ | $k\ge 1$ |
| $6\cdot 10^k-12$ | $k\ge 1$ |
| $10^k-2$ | $k\ge 5$ |

The result establishes membership in [A397260](https://oeis.org/A397260) for these five families. It leaves open whether a longer list of patterns describes every record.

## Proof outline

The scoreboard can be infinite even though a single comparison involves only finitely many divisors. The proof makes digit information do two different jobs.

1. **Lower bounds for the proposed records.** A few explicit divisors already have large digit products. The proof shows that their sum is large enough. It never needs a complete factorization of an arbitrarily long record.
2. **Upper bounds for challengers.** Write each divisor of a challenger as the integer divided by a complementary factor. Large complementary factors give small divisors. [A spacing argument](Proof/Blocks.lean) controls their combined contribution. For smaller complementary factors, leading digits constrain the quotient from above and below. Its last digits must solve a congruence. Every unspecified middle digit contributes at most nine.
3. **Unbounded lengths.** The upper and lower bounds have a common power of nine. Removing it allows one checked comparison to work for arbitrarily many middle digits. Additional estimates cover the narrow windows that are too close for this first comparison. The theorem [far_all](Proof/FarAll.lean) covers all exponents from 15 for the three families with leading multipliers, and from 16 for the two pure powers of ten minus a constant.
4. **Shorter lengths.** At scale $K$ the comparison targets in increasing order are $6\cdot10^K-12$, $8\cdot10^K-2$, $10^{K+1}-4$, $10^{K+1}-2$ and $16\cdot10^K-4$, subject to their starting exponents. The early record checks and [scale eight](Proof/Record39.lean) cover the first 39 targets. For scales 9 through 14 a [recursive proof](Proof/JoinGate.lean) either certifies a bound for an entire block or proves all its remaining branches. At a fixed length, [prime certificates](Proof/Pratt.lean) and [a divisor-sum bound](Proof/PrattChain.lean) settle individual comparisons. The [coverage argument](Proof/Switch.lean) combines the bands, so the verifier checks omissions as well as the arithmetic.

## How the proof matches Left to Solve’s four steps

[Reduction #280209](https://github.com/lefttosolve2/open-math-agents/pull/280209) groups the comparisons by size. [CertificateBridge.lean](Proof/CertificateBridge.lean) proves all four hypotheses using the modules in this repository.

| Step | What Lean verifies |
|---|---|
| H1 | The first 24 distinct record candidates, up to 1,599,996 |
| H2 | Ten more records, from 5,999,988 to 159,999,996 |
| H3 | A strict upper bound on every earlier competitor at scales 8 through 14 |
| H4 | All five families at every larger scale, with no upper limit |

[Assembled.lean](Proof/Assembled.lean) applies the reduction to those proofs. The reduction uses the import from this repository and the local name `RecordPacking.Target` for the registered proposition. Its mathematical content is unchanged. The three declarations in [the axiom report](audit.txt) cover the original result, the four hypotheses together, and the result obtained by applying the reduction. Left to Solve checks each submitted file independently.

## Reproduce the Lean verification

The proof is a modular Lean 4.33.1 development. The final statement is `OMA.S_oeis_a397260.verified_all`. It has no additional hypotheses. Its reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The local definitions and the five conclusions are copied from the registered statement. No proof of that statement is imported.

From the repository root, with Python 3.9 or later and Lean’s toolchain manager Elan installed, run

```sh
python verify.py --check-sources
lake update
lake exe cache get
lake env python verify.py
```

Use `python3` in place of `python` where necessary. The [Lake configuration](lakefile.toml) pins Mathlib to commit `0df444a360eaa60ab8c11dca51a86af692955474`. An existing compatible Mathlib project also works if its Lean binaries are on PATH and its libraries on LEAN_PATH.

The first command checks the file digests and the import graph. The last command compiles every local module in dependency order in a fresh temporary directory and checks the final axiom report. The many arithmetic certificates make this a substantial run. The source files contain the evidence checked by Lean, so the original certificate generators are unnecessary. Large numeral tables encode several computations at once. The proof includes the arithmetic lemmas that justify reading the resulting bounds.

## Provenance and status

The conjecture is credited to Sudharsan Rajendiran in the registered statement. The score is [A093811](https://oeis.org/A093811), formed using the decimal digit product [A007954](https://oeis.org/A007954). Some elementary digit lemmas in [Records.lean](Proof/Records.lean) were adapted from work by [@IbnouT](https://github.com/IbnouT). This development was produced with OpenAI Codex for [@bjquinn](https://github.com/bjquinn).

This is a locally kernel-checked, multi-file proof for independent review. It has not passed Left to Solve’s separate single-file submission process. No priority or acceptance claim is made here.
