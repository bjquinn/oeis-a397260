import PairHead
import PairSum
namespace RecordPacking.Window
open Finset Short Strips OMA.S_oeis_a397260 Short.Fixed.Frontier
open Short.Fixed.Frontier.Link

set_option maxRecDepth 9000

theorem correct {f : ℕ → ℕ} {x u v n : ℕ}
    (total : (∑ q ∈ Ico 1 100000, f q) ≤ u)
    (save : x+v ≤ f 1) (balance : u ≤ n+v) :
    x + f 2 + (∑ q ∈ Ico 3 100000, f q) ≤ n := by
  have h := (add_pair f 100000 (by decide)).trans_le total
  exact (show ∀ a b d : ℕ, a + b + d ≤ u → x + v ≤ a → x + b + d ≤ n by
    intro a b d hab hs
    omega) _ _ _ h save

theorem paid996 : Payment 5999999 996 6 := by
  have price : Front 5999999 996 6 2 ≤ 10511673228459612 + (1017-standard 6)*9^14 :=
    together (N:=100000) (x:=upper1 5999999 996 + boundTerm 5999999 w996 2)
      (f:=boundTerm 5999999 w996) (by decide) first996
      (tail_ok (by decide) (by decide) tab996)
      (correct (f:=boundTerm 5999999 w996) all_cost996 reduce996 (by decide))
  refine Or.inl ⟨2,by decide,?_⟩
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 100 price)
    (cap100 6 * 5^(2+3) * 9^(13-2))).trans_lt (by decide)

#print axioms paid996

theorem paid999 : Payment 9999999 999 10 := by
  have price : Front 9999999 999 10 2 ≤ 14912370562879746 + (1017-standard 10)*9^14 :=
    together (N:=100000) (x:=upper1 9999999 999 + boundTerm 9999999 w999 2)
      (f:=boundTerm 9999999 w999) (by decide) first999
      (tail_ok (by decide) (by decide) tab999)
      (correct (f:=boundTerm 9999999 w999) all_cost999 reduce999 (by decide))
  refine Or.inl ⟨2,by decide,?_⟩
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 100 price)
    (cap100 10 * 5^(2+3) * 9^(13-2))).trans_lt (by decide)

#print axioms paid999
end RecordPacking.Window

namespace RecordPacking.Short.Fixed.Frontier.Link
open Finset OMA.S_oeis_a397260

def FortySix : Prop :=
  ∀ x ∈ exceptional, x ≠ (7999999,798) → x ≠ (5999999,996) → x ≠ (9999999,999) →
    Payment x.1 x.2 (x.1/10^6+1)

theorem restore_three (h : FortySix) : FortyNine := by
  apply restore_price
  intro x hx ne
  by_cases e : x=(5999999,996)
  · subst x
    exact RecordPacking.Window.paid996
  by_cases e' : x=(9999999,999)
  · subst x
    exact RecordPacking.Window.paid999
  exact h x hx ne e e'

#print axioms restore_three
end RecordPacking.Short.Fixed.Frontier.Link
