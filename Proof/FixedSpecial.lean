import FixedOrdinary
namespace RecordPacking.Short.Fixed
open Finset OMA.S_oeis_a397260

def triple (p r e : ℕ) :=
  if p/10^6=9799999 ∧ r=998 then 88*9^15
  else paired p r 10 e + allowance p r 10 e 14

def other (p r e q : ℕ) := if q=6 ∧ e=1 then 0 else allowance p r 10 e q

theorem triple_bound {m p r e l : ℕ}
    (hp : p=m/10^(3+l)) (hr : r=m%10^3)
    (he : m+e < 10*10^(15+l)) (hs : 10^12 ≤ p) :
    9*(via m 1+via m 2+via m 14) ≤ triple p r e * 9^l := by
  unfold triple
  split
  next h =>
    obtain ⟨hp',hr'⟩ := h
    have lo : 97*10^(11+3+l) ≤ m := by
      rw [show 11+3+l=11+(3+l) by omega,pow_add,← mul_assoc,
        ← Nat.le_div_iff_mul_le (by positivity),← hp]
      omega
    have hi : m < 98*10^(11+3+l) := by
      rw [show 11+3+l=11+(3+l) by omega,pow_add,← mul_assoc,
        ← Nat.div_lt_iff_lt_mul (by positivity),← hp]
      omega
    rw [show 11+3+l=11+l+3 by omega] at lo hi
    have y : m%1000=998 := hr.symm.trans hr'
    have a := Paired.fourteen lo hi y
    have lead : m/2/10^(11+l+3) = 48 := by
      rw [Nat.div_div_eq_div_mul]
      apply Nat.div_eq_of_lt_le <;> omega
    have u := digProd_suffix_bound (m/2) (11+l+3)
    rw [lead,show digProd 48=32 by decide] at u
    have b : via m 2 ≤ 32*9^(11+l+3) := by
      unfold via
      split
      · exact u
      · exact Nat.zero_le _
    have t : via m 1=digProd m := by simp [via]
    rw [t,show 88*9^15*9^l=9*(88*9^(11+l+3)) by ring]
    omega
  next =>
    rw [Nat.mul_add,add_mul]
    exact Nat.add_le_add (pair_projection hp hr he (by omega))
      (projection hp hr he (by decide : 0<14) (by omega))

theorem extra_head {m p r e l : ℕ}
    (hp : p=m/10^(3+l)) (hr : r=m%10^3)
    (he : m+e < 10*10^(15+l)) (hs : 10^12 ≤ p)
    (exactly : e < 12 → m+e+1=10*10^(15+l)) :
    9*(∑ q ∈ Ico 1 (10^7), via m q) ≤
      (triple p r e + ∑ q ∈ (Ico 3 (10^7)).erase 14, other p r e q)*9^l := by
  have front : Ico (1:ℕ) 3 = {1,2} := by decide
  have mid : 14 ∈ Ico (3:ℕ) (10^7) := mem_Ico.mpr ⟨by decide,by decide⟩
  rw [← sum_Ico_consecutive (via m) (by decide : 1 ≤ 3) (by decide : 3 ≤ (10:ℕ)^7),
    front,sum_insert (by decide),sum_singleton,← sum_erase_add _ (via m) mid,
    add_comm (∑ q ∈ (Ico 3 (10^7)).erase 14, via m q),← add_assoc, Nat.mul_add,add_mul]
  refine Nat.add_le_add (triple_bound hp hr he hs) ?_
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro q h
  have bd := mem_Ico.mp (mem_of_mem_erase h)
  unfold other
  split
  next h6 =>
    obtain ⟨rfl,rfl⟩ := h6
    have eq : m=10^(15+l+1)-2 := by
      have t := exactly (by decide)
      rw [pow_succ']
      omega
    rw [eq,Paired.no_six]
    simp
  next =>
    exact projection hp hr he (by omega) (by omega)

#print axioms triple_bound
#print axioms extra_head
end RecordPacking.Short.Fixed
