import Clip
import SevenGrid

namespace RecordPacking.Quarter.Last
open Grid (vec)
open Strips Short DoubleGrid Seven

def price (p r q : ℕ) := DoubleGrid.high p q * coeff (vec (q%100)) r - 1611
def lump (p : ℕ) := total (fun q => Clip.clip (DoubleGrid.high p q * vec (q%100)) 1611) 1 11

def saving (p r a k q : ℕ) :=
  let v := coeff (vec (q%100)) r
  if v=0 then 0 else
    (DoubleGrid.high p q * v - 1611) * 9 -
      ((if k=0 then raw (a*100+r) q else if k=3 then DoubleGrid.high a q * v else revised a k r q) - 14500)

def win (p r a k baseCost t j : ℕ) : Bool :=
  decide (baseCost < t + total (saving p r a k) 1 j)

def inspect (p r a baseCost : ℕ) : ℕ → Bool
  | 0 =>
    let m := a*100+r
    let t := threshold m
    decide (m<135000000 ∨ 159999996≤m) ||
    win p r a 0 baseCost t 2 || win p r a 0 baseCost t 4 ||
    win p r a 0 baseCost t 6 || win p r a 0 baseCost t 8 ||
    win p r a 0 baseCost t 11 ||
    decide (total (raw m) 1 14 + 2150000 < t)
  | k+1 =>
    let t := threshold (a*10^(k+1)*100)
    decide ((a+1)*10^(k+1)*100 ≤ 135000000) ||
    win p r a (k+1) baseCost t 2 ||
    win p r a (k+1) baseCost t 4 ||
    win p r a (k+1) baseCost t 6 ||
    (List.range 10).all (fun i => inspect p r (a*10+i) baseCost k)

def checkRow (p r z : ℕ) : Bool :=
  let fee := coeff z r * 9 + 18900000
  decide (fee < threshold (p*1000000)) ||
    (List.range 10).all (fun i => inspect p r (p*10+i) fee 3)

def batch (p z : ℕ) : Bool :=
  decide (81*DoubleGrid.bound p < Clip.guardBit ∧ lump p = z) &&
  (List.range 100).all (fun r => checkRow p r z)

def Passed (p : ℕ) := ∃ z : ℕ, batch p z = true
end RecordPacking.Quarter.Last
