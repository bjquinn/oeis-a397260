import HeadCertificate
namespace RecordPacking.Short
open Finset OMA.S_oeis_a397260

/-- Only the final four places are expanded when evaluating the bound. -/
def fast : ℕ → ℕ → ℕ
  | 0, n => max 1 n
  | i+1, n => if n < 10 then max 1 n else n%10 * fast i (n/10)

def highCost (p q : ℕ) : ℕ :=
  if q ≥ 1000 then 0 else
  let b := if q < 10 then 10 else if q < 100 then 100 else 1000
  let y := ((p+1)*b-1)/q
  let z := fast 4 y
  let v := y/10*10
  let w := if p*b < v*q then max z (fast 4 (v-1)) else z
  w * (if q < 10 then 81 else if q < 100 then 9 else 1)

def tree (p q : ℕ) : ℕ → ℕ
  | 0 => highCost p q
  | i+1 => tree p q i + tree p (q+2^i) i

def passes (T c p h : ℕ) : Bool :=
  decide (100 * tree p 1 10 + cap100 c * 125 * 9^h < 100 * T * 9^(h+1))

def checkPrefix (T c p h : ℕ) : ℕ → Bool
  | 0 => passes T c p h
  | n+1 => passes T c p h ||
      (List.range 10).all fun i => checkPrefix T c (p*10+i) (h+1) n

end RecordPacking.Short
