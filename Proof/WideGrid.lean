import GridFinal

namespace RecordPacking.Uniform
open Finset Strips Short OMA.S_oeis_a397260
open Grid (vec)
def headCost (p q : ℕ) : ℕ :=
  if q ≥ 1000 then 0 else
  let b := if q < 10 then 10 else if q < 100 then 100 else 1000
  let y := ((p+1)*b-1)/q
  let z := fast 6 y
  let v := y/10*10
  let w := if p*b < v*q then max z (fast 6 (v-1)) else z
  w * (if q < 10 then 81 else if q < 100 then 9 else 1)


def fee (p r q : ℕ) := headCost p q * coeff (vec (q%100)) r
def bill (p r : ℕ) := total (fee p r) 1 10

def fan (t p r : ℕ) := (List.range 10).all fun i =>
  decide (bill (10*p+i) r < t*9) ||
  (List.range 10).all (fun j => decide (bill ((10*p+i)*10+j) r < t*81))

def acceptable (p t z : ℕ) : Bool :=
  Grid.markCheck p t z &&
    (List.range 100).all (fun r => decide (coeff z r = 0) || fan t p r)

def Passed (p t : ℕ) := ∃ z, acceptable p t z = true
end RecordPacking.Uniform
