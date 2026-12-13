import DoubleGrid
import BudgetGrid

namespace RecordPacking.Quarter.Seven
open Strips Short DoubleGrid
open Grid (vec)

def reserveAt (p : ℕ) := if p<60 then 3850000 else if p<80 then 6250000 else if p<100 then 9000000 else 18900000
def threshold (m : ℕ) :=
  (if m<59999988 then 582 else if m<79999998 then 747 else if m<99999996 then 846 else
    if m<99999998 then 972 else 1017) * 9^5

def raw (m q : ℕ) := if m%q=0 then fast 8 (m/q) else 0
def saving (p r a k q : ℕ) :=
  let v := coeff (vec (q%100)) r
  if v=0 then 0 else
    DoubleGrid.high p q * v * 9 - (if k=0 then raw (a*100+r) q else if k=3 then DoubleGrid.high a q * v else revised a k r q)

def win (p r a k baseCost t j : ℕ) : Bool :=
  decide (baseCost < t + total (saving p r a k) 1 j)

def inspect (p r a baseCost : ℕ) : ℕ → Bool
  | 0 =>
    let m := a*100+r
    let t := threshold m
    decide (m<35900000 ∨ 159999996≤m) ||
    win p r a 0 baseCost t 2 || win p r a 0 baseCost t 4 ||
    win p r a 0 baseCost t 6 || win p r a 0 baseCost t 8 ||
    win p r a 0 baseCost t 11 ||
    decide (total (raw m) 1 14 + 2150000 < t)
  | k+1 =>
    let t := threshold (a*10^(k+1)*100)
    decide ((a+1)*10^(k+1)*100 ≤ 35900000) ||
    win p r a (k+1) baseCost t 2 ||
    win p r a (k+1) baseCost t 4 ||
    win p r a (k+1) baseCost t 6 ||
    (List.range 10).all (fun i => inspect p r (a*10+i) baseCost k)

def checkRow (p r z : ℕ) : Bool :=
  let fee := coeff z r * 9 + reserveAt p
  decide (fee < threshold (p*1000000)) ||
    (List.range 10).all (fun i => inspect p r (p*10+i) fee 3)

def batch (p z : ℕ) : Bool :=
  decide (81*DoubleGrid.bound p < Strips.base ∧ big vec p = z) &&
  (List.range 100).all (fun r => checkRow p r z)

def Passed (p : ℕ) := ∃ z : ℕ, batch p z = true
end RecordPacking.Quarter.Seven
