import FarFour
import Ord16x26
namespace RecordPacking.Short.Fixed.Frontier.Link
open Finset OMA.S_oeis_a397260 RecordPacking.Matrix

theorem far_all :
    (∀ k : ℕ, 15 ≤ k → IsRecord (8 * 10 ^ k - 2)) ∧
    (∀ k : ℕ, 15 ≤ k → IsRecord (16 * 10 ^ k - 4)) ∧
    (∀ k : ℕ, 16 ≤ k → IsRecord (10 ^ k - 4)) ∧
    (∀ k : ℕ, 15 ≤ k → IsRecord (6 * 10 ^ k - 12)) ∧
    (∀ k : ℕ, 16 ≤ k → IsRecord (10 ^ k - 2)) := by
  obtain ⟨a,b,c,d⟩ := far_four
  refine ⟨a,?_,b,c,d⟩
  intro k hk
  have all (c : ℕ) (hc : c ∈ Icc 4 16) : Row c := by
    by_cases h : c=16
    · subst c; exact ordinary16
    exact below_sixteen c (mem_Icc.mpr ⟨(mem_Icc.mp hc).1,by have := (mem_Icc.mp hc).2; omega⟩)
  refine above (by decide) (by decide) (by decide) (by decide)
    (fun m t hm hi => (five_range hm hi).trans_le (Nat.mul_le_mul_right _ (by decide : 846≤1017)))
    ?_ prices.2.1 all hk
  intro t
  have z := lower_sixteen (t+1)
  rw [pow_succ 9 t] at z
  exact le_trans (by ring_nf; omega) z

theorem only_finite (scores : EightOn) : Target := by
  apply five_left scores
  intro c hc
  simp at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl
  · exact ordinary6
  · exact ordinary8
  · exact ordinary9
  · exact ordinary10
  · exact ordinary16

#print axioms far_all
#print axioms only_finite
end RecordPacking.Short.Fixed.Frontier.Link