import DoubleGrid
import BudgetGrid

namespace RecordPacking.Quarter.Next
open Strips Short DoubleGrid
open Grid (vec)

def reserveAt (p : ℕ) := if p<80 then 340000 else if p<100 then 490000 else 1070000
def threshold (m : ℕ) :=
  (if m<7999998 then 747 else if m<9999996 then 846 else
    if m<9999998 then 972 else 1017) * 9^4

def raw (m q : ℕ) := if m%q=0 then fast 7 (m/q) else 0
def saving (p r a k q : ℕ) :=
  let v := coeff (vec (q%100)) r
  if v=0 then 0 else
    DoubleGrid.high p q * v - (if k=0 then raw (a*100+r) q else revised a k r q)

def win (p r a k baseCost t j : ℕ) : Bool :=
  decide (baseCost < t + total (saving p r a k) 1 j)

def inspect (p r a baseCost : ℕ) : ℕ → Bool
  | 0 =>
    let m := a*100+r
    let t := threshold m
    decide (m<5999988 ∨ 15999996≤m) ||
    win p r a 0 baseCost t 2 || win p r a 0 baseCost t 4 ||
    win p r a 0 baseCost t 6 || win p r a 0 baseCost t 8 ||
    win p r a 0 baseCost t 11 ||
    decide (total (raw m) 1 13 + 184320 < t)
  | k+1 =>
    let t := threshold (a*10^(k+1)*100)
    decide ((a+1)*10^(k+1)*100 ≤ 5999988) ||
    win p r a (k+1) baseCost t 2 ||
    win p r a (k+1) baseCost t 4 ||
    win p r a (k+1) baseCost t 6 ||
    (List.range 10).all (fun i => inspect p r (a*10+i) baseCost k)

def checkRow (p r z : ℕ) : Bool :=
  let fee := coeff z r + reserveAt p
  decide (fee < threshold (p*100000)) ||
    (List.range 10).all (fun i => inspect p r (p*10+i) fee 2)

def batch (p z : ℕ) : Bool :=
  decide (81*DoubleGrid.bound p < Strips.base ∧ big vec p = z) &&
  (List.range 100).all (fun r => checkRow p r z)

def Passed (p : ℕ) := ∃ z : ℕ, batch p z = true
end RecordPacking.Quarter.Next
