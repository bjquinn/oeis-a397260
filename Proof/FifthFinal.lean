import Fifth459
import Fifth475
import Fifth478
import Fifth479
import Fifth487
import Fifth496
import Fifth499
import FullLaw
import ElevenFinal

namespace RecordPacking.Short.Fixed.Frontier.Link
open Finset OMA.S_oeis_a397260

set_option maxHeartbeats 5000000 in
theorem fifth_masks : ∀ i ∈ range 100, (Grid.mask 5).testBit i = false →
    400+i=459 ∨ 400+i=466 ∨ 400+i=467 ∨ 400+i=469 ∨ 400+i=475 ∨ 400+i=476 ∨ 400+i=477 ∨ 400+i=478 ∨ 400+i=479 ∨ 400+i=487 ∨ 400+i=488 ∨ 400+i=489 ∨ 400+i=496 ∨ 400+i=497 ∨ 400+i=498 ∨ 400+i=499 := by decide +kernel

theorem all_five (P r : ℕ) (lo : 4000000 ≤ P) (hi : P < 5000000) :
    Cheap P r 5 582 := by
  let i := P/10000-400
  have hi' : i<100 := by unfold i; omega
  have e : P/10^4=400+i := by unfold i; omega
  by_cases h : (Grid.mask 5).testBit i = true
  · exact selected_ok (c:=5) (P:=P) ⟨by decide,i,hi',h,e⟩ r
  have v := fifth_masks i (mem_range.mpr hi') (by simpa using h)
  rcases v with a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a
  · rw [a] at e
    exact Extend.checked_ok r lo hi e Extend.checked459
  · rw [a] at e
    exact Extend.checked_ok r lo hi e Extend.checked466
  · rw [a] at e
    exact Extend.checked_ok r lo hi e Extend.checked467
  · rw [a] at e
    exact Extend.checked_ok r lo hi e Extend.checked469
  · rw [a] at e
    exact Extend.checked_ok r lo hi e Extend.checked475
  · rw [a] at e
    exact Extend.checked_ok r lo hi e Extend.checked476
  · rw [a] at e
    exact Extend.checked_ok r lo hi e Extend.checked477
  · rw [a] at e
    exact Extend.full_ok r lo hi e Extend.checked478
  · rw [a] at e
    exact Extend.full_ok r lo hi e Extend.checked479
  · rw [a] at e
    exact Extend.checked_ok r lo hi e Extend.checked487
  · rw [a] at e
    exact Extend.checked_ok r lo hi e Extend.checked488
  · rw [a] at e
    exact Extend.full_ok r lo hi e Extend.checked489
  · rw [a] at e
    exact Extend.checked_ok r lo hi e Extend.checked496
  · rw [a] at e
    exact Extend.checked_ok r lo hi e Extend.checked497
  · rw [a] at e
    exact Extend.checked_ok r lo hi e Extend.checked498
  · rw [a] at e
    exact Extend.full_ok r lo hi e Extend.checked499

theorem before_five {m l : ℕ} (hm : 0<m) (hu : m<5*10^(15+l)) :
    A m < 582*9^(13+l) := by
  by_cases a : m < 4*10^(15+l)
  · exact before_four hm a
  let P := m / 10^(9+l)
  have pos : 0 < (10:ℕ)^(9+l) := by positivity
  have lo : 4000000 ≤ P := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [show 15+l=6+(9+l) by omega,pow_add,← mul_assoc] at a
    exact le_of_not_gt a
  have hi : P < 5000000 := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [show 15+l=6+(9+l) by omega,pow_add,← mul_assoc] at hu
    exact hu
  exact cheap_ok (l:=l) (by decide) hm hu rfl rfl (all_five P (m%1000) lo hi)

def TenRows : Prop := ∀ c ∈ Icc 6 16, c ≠ 11 → (Trace.root c).Incomplete c 6 (c-1)

theorem ten_bulk (rows : TenRows) : Bulk := by
  intro c hc P hP r hr out
  obtain ⟨lo,hi⟩ := mem_Icc.mp hc
  obtain ⟨ll,uu⟩ := mem_Ico.mp hP
  by_cases e : c = 4
  · subst c
    exact all_four P r ll uu
  by_cases e' : c = 5
  · subst c
    exact all_five P r ll uu
  by_cases z : c = 11
  · subst c
    exact all_eleven P r ll uu
  have hp : P/10^6=c-1 := by omega
  apply follows (close_tree (rows c (mem_Icc.mpr ⟨by omega,hi⟩) z)) hr hp out
  rw [Trace.complete c lo hi]
  exact full r (mem_range.mpr hr)

theorem after_five (scores : OpenScores) (rows : TenRows) (payments : FortyNine) : Target := by
  obtain ⟨a,b,c,f,g⟩ := scores
  exact suffices_all ⟨regain a,regain b,regain c,regain f,regain g⟩
    (ten_bulk rows) (all_cells payments)

#print axioms all_five
#print axioms before_five
#print axioms after_five
end RecordPacking.Short.Fixed.Frontier.Link
