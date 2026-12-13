import GridUse
import GridRuns
namespace RecordPacking.Grid
open Finset Short OMA.S_oeis_a397260

def target (c : ℕ) := if c ≤ 6 then 582 else if c ≤ 8 then 747 else 846

theorem quotas : ∀ c ∈ Icc 4 10,
    100*limit c + cap100 c*125*9^(2+2) ≤ 100*target c*9^(2+3) := by decide +kernel

theorem all_rows {c : ℕ} (hc : c ∈ Icc 4 10) : rows c := by
  rw [mem_Icc] at hc
  rcases (show c=4 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8 ∨ c=9 ∨ c=10 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact run4
  · exact run5
  · exact run6
  · exact run7
  · exact run8
  · exact run9
  · exact run10

theorem intervals {m l c i : ℕ} (hc : c ∈ Icc 4 10) (hi : i < 100)
    (bit : (mask c).testBit i = true)
    (lo : ((c-1)*100+i)*10^(l+5) ≤ m) (hu : m < ((c-1)*100+i+1)*10^(l+5)) :
    A m < target c * 9^(l+5) := by
  have test := all_rows hc i (mem_range.mpr hi) bit
  have quota := quotas c hc
  obtain ⟨hl,hh⟩ := mem_Icc.mp hc
  have hp : 0 < (c-1)*100+i := by omega
  have hm := lt_of_lt_of_le (by positivity : 0 < ((c-1)*100+i)*10^(l+5)) lo
  have cap : m < c*10^(2+l+5) := by
    rw [show 2+l+5=2+(l+5) by omega,pow_add 10 2,← mul_assoc]
    exact hu.trans_le (Nat.mul_le_mul_right _ (by omega))
  have z := grid_pass (mem_Ico.mpr ⟨by omega,by omega⟩) hm cap hp lo hu quota test
  rwa [show 2+l+3=l+5 by omega] at z

#print axioms intervals
end RecordPacking.Grid
