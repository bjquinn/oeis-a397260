import ElevenA
import ElevenB
import ElevenC
import ElevenD
import ElevenE
import ElevenF
import ElevenG
import ElevenH
import ElevenI
import ElevenJ
import ElevenBuy
import WideFinal

namespace RecordPacking.Short.Fixed.Frontier.Link
open Finset OMA.S_oeis_a397260 Eleven

theorem checked_slots (i : ℕ) (hi : i<100) : Eleven.slot i = true := by
  have group (a : ℕ) (h : a<10) : ∀ j ∈ Finset.range 10, Eleven.slot (10*a+j)=true := by
    have e : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ten0
    · exact ten1
    · exact ten2
    · exact ten3
    · exact ten4
    · exact ten5
    · exact ten6
    · exact ten7
    · exact ten8
    · exact ten9
  have v := group (i/10) (by omega) (i%10) (mem_range.mpr (by omega))
  rwa [show 10*(i/10)+i%10=i by omega] at v

theorem all_eleven (P r : ℕ) (lo : 10000000 ≤ P) (hi : P < 11000000) :
    Cheap P r 11 1017 := by
  let i := P/10000-1000
  have hi' : i<100 := by unfold i; omega
  exact cleared (checked_slots i hi') (by unfold i; omega) hi'

theorem band_eleven {m l : ℕ} (lo : 10*10^(15+l) ≤ m) (hu : m < 11*10^(15+l)) :
    A m < 1017*9^(13+l) := by
  let P := m / 10^(9+l)
  have pos : 0 < (10:ℕ)^(9+l) := by positivity
  have left : 10000000 ≤ P := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [show 15+l=6+(9+l) by omega,pow_add,← mul_assoc] at lo
    exact lo
  have right : P < 11000000 := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [show 15+l=6+(9+l) by omega,pow_add,← mul_assoc] at hu
    exact hu
  have hm : 0<m := lt_of_lt_of_le (by positivity) lo
  exact cheap_ok (l:=l) (by decide) hm hu rfl rfl (all_eleven P (m%1000) left right)

def ElevenRows : Prop := ∀ c ∈ Icc 5 16, c ≠ 11 → (Trace.root c).Incomplete c 6 (c-1)

theorem reduced_bulk (rows : ElevenRows) : Bulk := by
  intro c hc P hP r hr out
  obtain ⟨lo,hi⟩ := mem_Icc.mp hc
  obtain ⟨ll,uu⟩ := mem_Ico.mp hP
  by_cases e : c = 4
  · subst c
    exact all_four P r ll uu
  by_cases z : c = 11
  · subst c
    exact all_eleven P r ll uu
  have hp : P/10^6=c-1 := by omega
  apply follows (close_tree (rows c (mem_Icc.mpr ⟨by omega,hi⟩) z)) hr hp out
  rw [Trace.complete c lo hi]
  exact full r (mem_range.mpr hr)

theorem after_eleven (scores : OpenScores) (rows : ElevenRows) (payments : FortyNine) : Target := by
  obtain ⟨a,b,c,f,g⟩ := scores
  exact suffices_all ⟨regain a,regain b,regain c,regain f,regain g⟩
    (reduced_bulk rows) (all_cells payments)

#print axioms all_eleven
#print axioms band_eleven
#print axioms after_eleven
end RecordPacking.Short.Fixed.Frontier.Link
