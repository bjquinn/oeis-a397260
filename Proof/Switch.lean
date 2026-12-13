import JoinGate
import Audit39

namespace RecordPacking.Deep
open Finset OMA.S_oeis_a397260 Short Short.Fixed.Frontier Short.Fixed.Frontier.Link
open Thin Finite
set_option maxHeartbeats 3600000

theorem choice (series : ∀ c ∈ Icc 4 16, Range c) : NineOn := by
  intro k hk m hm _
  obtain ⟨lo,hi⟩ := mem_Ico.mp hm
  have h : 9≤k := (mem_Icc.mp hk).1
  have lower : 3*10^k ≤ m := by
    unfold cutoff at lo
    rw [if_neg (by omega : k≠6)] at lo
    have a : 10^k = 10^(k-2)*100 := by rw [show (100:ℕ)=10^2 by decide,← pow_add,Nat.sub_add_cancel (by omega : 2≤k)]
    rw [a]
    omega
  have upper : m < 16*10^k := by omega
  have pos : 0<10^k := by positivity
  have a := (Nat.le_div_iff_mul_le pos).mpr lower
  have b := (Nat.div_lt_iff_lt_mul pos).mpr upper
  have t := series (m/10^k+1) (mem_Icc.mpr ⟨by omega,by omega⟩) k hk
  exact t m (by rw [Nat.add_sub_cancel]; exact Nat.div_mul_le_self _ _)
    ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)) hi

theorem small {c : ℕ} (hc : 3≤c) (ok : Matrix.Band c (standard c) 8) : Range c := by
  intro k hk
  exact Finite.interval hc ((by decide : 8≤9).trans (mem_Icc.mp hk).1) ok

theorem range4 : Range 4 := small (by decide) thin4
theorem range5 : Range 5 := small (by decide) thin5
theorem range11 : Range 11 := small (by decide) thin11
theorem range13 : Range 13 := small (by decide) thin13

theorem combination (series : ∀ c ∈ Icc 4 16, Range c) : Target :=
  after_eight (choice series)

#print axioms combination
end RecordPacking.Deep
