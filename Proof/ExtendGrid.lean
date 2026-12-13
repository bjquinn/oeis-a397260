import WideBuy
namespace RecordPacking.Extend
open Finset Strips Short Uniform
open Grid (vec)

def cost (p q : ℕ) :=
  if q ≥ 10000 then 0 else
  let b := if q < 10 then 10 else if q < 100 then 100 else if q < 1000 then 1000 else 10000
  lastBound p q b * (if q < 10 then 729 else if q < 100 then 81 else if q < 1000 then 9 else 1)

def line (p r q : ℕ) :=
  let v := coeff (vec (q%100)) r
  if v=0 then 0 else cost p q * v
def extra (p r : ℕ) := total (line p r) 1 14
def test (p r j : ℕ) :=
  decide (bill p r < 19251614 * 9^j) || decide (extra p r < 233724143 * 9^j)

def visit (p r : ℕ) : ℕ → Bool
  | 0 => test p r 3
  | i+1 => test p r (3-(i+1)) ||
    (List.range 10).all (fun k => visit (p*10+k) r i)

def flag (p z r : ℕ) :=
  decide (coeff z r = 0) ||
  (List.range 10).all (fun i => visit (p*10+i) r 2)

def Checked (p : ℕ) := ∃ z, Grid.markCheck p 19251614 z = true ∧
    ∀ r ∈ Finset.range 100, flag p z r = true

end RecordPacking.Extend
