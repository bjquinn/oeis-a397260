import WideBuy
import WideFour
import Record29

namespace RecordPacking.Short.Fixed.Frontier.Link
open Finset OMA.S_oeis_a397260

theorem all_four (P r : ℕ) (lo : 3000000 ≤ P) (hi : P < 4000000) :
    Cheap P r 4 582 := by
  let i := P / 10000 - 300
  have hi' : i < 100 := by unfold i; omega
  have e : P/10^4=300+i := by unfold i; omega
  by_cases h : (Grid.mask 4).testBit i = true
  · exact selected_ok (c:=4) (P:=P) ⟨by decide,i,hi',h,e⟩ r
  have v := Uniform.finish4 i (mem_range.mpr hi') (by simpa using h)
  have ok : Uniform.Passed (300+i) 22294278 := by
    rcases v with a|a|a|a
    · rw [a]; exact Uniform.part359
    · rw [a]; exact Uniform.part389
    · rw [a]; exact Uniform.part398
    · rw [a]; exact Uniform.part399
  exact Uniform.good r (by decide) (by omega) (by omega) e (by decide) ok

/-- Every positive score below four times the scale, for all K >= 15. -/
theorem before_four {m l : ℕ} (hm : 0<m) (hu : m<4*10^(15+l)) :
    A m < 582*9^(13+l) := by
  by_cases a : m < 3*10^(15+l)
  · rw [show 13+l=(8+l)+5 by omega]
    exact Grid.seven hm (by
      rw [show 15+l=2+(8+l+5) by omega,pow_add,← mul_assoc] at a
      exact a.trans_le (Nat.mul_le_mul_right _ (by decide)))
  let P := m / 10^(9+l)
  have pos : 0 < (10:ℕ)^(9+l) := by positivity
  have lo : 3000000 ≤ P := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [show 15+l=6+(9+l) by omega,pow_add,← mul_assoc] at a
    exact le_of_not_gt a
  have hi : P < 4000000 := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [show 15+l=6+(9+l) by omega,pow_add,← mul_assoc] at hu
    exact hu
  exact cheap_ok (l:=l) (by decide) hm hu rfl rfl (all_four P (m%1000) lo hi)

def TwelveRows : Prop := ∀ c ∈ Icc 5 16, (Trace.root c).Incomplete c 6 (c-1)

theorem remaining_bulk (rows : TwelveRows) : Bulk := by
  intro c hc P hP r hr out
  obtain ⟨lo,hi⟩ := mem_Icc.mp hc
  obtain ⟨ll,uu⟩ := mem_Ico.mp hP
  by_cases e : c = 4
  · subst c
    exact all_four P r ll uu
  have hp : P/10^6=c-1 := by omega
  apply follows (close_tree (rows c (mem_Icc.mpr ⟨by omega,hi⟩))) hr hp out
  rw [Trace.complete c lo hi]
  exact full r (mem_range.mpr hr)

theorem after_four (scores : OpenScores) (rows : TwelveRows) (payments : FortyNine) : Target := by
  obtain ⟨a,b,c,f,g⟩ := scores
  exact suffices_all ⟨regain a,regain b,regain c,regain f,regain g⟩
    (remaining_bulk rows) (all_cells payments)

#print axioms all_four
#print axioms before_four
#print axioms after_four
end RecordPacking.Short.Fixed.Frontier.Link
