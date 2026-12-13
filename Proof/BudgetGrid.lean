import QuarterTail

namespace RecordPacking.Quarter
open Strips Short Grid

def original (p r q : ℕ) := highCost p q * coeff (vec (q%100)) r

def revised (a k r q : ℕ) : ℕ :=
  if k=0 then
    let m := a*100+r
    if m%q=0 then fast 6 (m/q) else 0
  else
    let lead := if k=2 ∧ q<10 then endpoint a q 10 * 9 else endpoint a q (10^k)
    lead * coeff (vec (q%100)) r

def win (p r a k baseCost j : ℕ) : Bool :=
  decide (baseCost < 582*9^4 +
    total (fun q => original p r q - revised a k r q) 1 j)

def fine (p r a baseCost : ℕ) : ℕ → Bool
  | 0 => decide (5999988 ≤ a*100+r) ||
      win p r a 0 baseCost 2 || win p r a 0 baseCost 4 || win p r a 0 baseCost 6 ||
      win p r a 0 baseCost 8 || win p r a 0 baseCost 10
  | k+1 => win p r a (k+1) baseCost 4 ||
      (List.range 10).all (fun i => fine p r (a*10+i) baseCost k)

def pocket (p r z : ℕ) : Bool :=
  let fee := coeff z r + reserve r
  decide (fee < 582*9^4) ||
    (List.range 10).all (fun i => fine p r (p*10+i) fee 2)

def batch (p z : ℕ) : Bool :=
  decide (81*Grid.bound p < Strips.base ∧ big vec p = z) &&
  (List.range 100).all (fun r => pocket p r z)

def Passed (p : ℕ) := ∃ z : ℕ, batch p z = true
end RecordPacking.Quarter
