import WideLaw
namespace RecordPacking.Eleven
open Finset Strips Short
open Grid (vec)

def high (p q : ℕ) : ℕ :=
  if q ≥ 2000 then 0 else
  let b := if q < 10 then 10 else if q < 100 then 100 else 1000
  let y := ((p+1)*b-1)/q
  let z := fast 6 y
  let v := y/10*10
  let w := if p*b < v*q then max z (fast 6 (v-1)) else z
  w * (if q < 10 then 81 else if q < 100 then 9 else 1)


def unitPrice (p q : ℕ) := (high p q + 15) / 16
def whole (p : ℕ) := total (fun q => unitPrice p q * vec (q%100)) 1 11
def cover (p : ℕ) := total (unitPrice p) 1 11
def chargeAt (p r : ℕ) := ∑ q ∈ Ico 1 2049, unitPrice p q * coeff (vec (q%100)) r

def check (p t : ℕ) : Bool := decide
  (t ≤ base/2 ∧ 81*cover p + (base/2-t) < base ∧
    ((whole p+(base/2-t)*repunit 100) &&& (base/2*repunit 100)) = 0)

def slot (i : ℕ) := if i=79 then
    (List.range 10).all (fun k => check (10790+k) 18791421)
  else check (1000+i) 2087935

end RecordPacking.Eleven
