import RangeCheck
import RangeSound
namespace RecordPacking.Short
open Finset OMA.S_oeis_a397260

theorem double_range {m t : ℕ} (hm : 0 < m) (hi : m < 2*10^(t+6)) :
    A m < 582*9^(t+4) := by
  by_cases he : m < 10^(t+6)
  · have g := global_bound hm he
    rw [show t+6=t+4+2 by omega, pow_add 9 (t+4)] at g
    have hp : 0 < (9:ℕ)^(t+4) := by positivity
    omega
  let p := m/10^(t+5)
  have b : 0 < (10:ℕ)^(t+5) := by positivity
  have hp : p ∈ Ico 10 20 := by
    refine mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le b).mpr ?_,(Nat.div_lt_iff_lt_mul b).mpr ?_⟩
    · rw [← pow_succ' 10 (t+5)]
      exact le_of_not_gt he
    · rw [pow_succ' 10 (t+5),← mul_assoc] at hi
      exact hi
  have hh := clear_prefix (p:=p) (h:=1) (l:=t+2) (c:=2) (by decide) hm
    (by rw [show 1+(t+2)+3=t+6 by omega]; exact hi)
    (Nat.div_mul_le_self m (10^(t+5)))
    ((Nat.div_lt_iff_lt_mul b).mp (by omega : m/10^(t+5) < p+1)) (by omega : 2 ≤ t+2)
    (band2 p hp)
  rwa [show 1+(t+2)+1=t+4 by omega] at hh

#print axioms double_range
end RecordPacking.Short
