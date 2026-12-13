import GridPass
import Frontier
namespace RecordPacking.Grid
open Finset Strips Short OMA.S_oeis_a397260 Inner Short.Fixed.Frontier

theorem len_cases {q : ℕ} (h : q ∈ Ico 1 1000) :
    len 6 q = if q<10 then 1 else if q<100 then 2 else 3 := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp h
  unfold len
  by_cases s : q<10
  · rw [if_pos s,Nat.log_eq_zero_iff.mpr (Or.inl s)]
    decide
  rw [if_neg s]
  by_cases s' : q<100
  · rw [if_pos s',Nat.log_eq_of_pow_le_of_lt_pow (by omega : 10^1 ≤ q) (by omega)]
    decide
  rw [if_neg s',Nat.log_eq_of_pow_le_of_lt_pow (by omega : 10^2 ≤ q) (by omega)]
  decide

theorem enough {p q : ℕ} (hp : 0 < p) (hq : q ∈ Ico 1 1000) :
    Wide p 6 (len 6) q ∧ upper p 6 (len 6) q ≤ highCost p q := by
  have lo := (mem_Ico.mp hq).1
  have hi := (mem_Ico.mp hq).2
  have a : q ≤ 10^(len 6 q) ∧ 10^(len 6 q) ≤ 10*q ∧ len 6 q ≤ 3 := by
    rw [len_cases hq]
    split
    · omega
    split <;> omega
  refine ⟨⟨by omega,a.1.trans (Nat.le_mul_of_pos_left _ hp)⟩,?_⟩
  have b : lead p (len 6 q) q ≤ Short.endpoint p q (10^(len 6 q)) := by
    unfold lead
    apply Finset.sup_le
    intro x hx
    exact endpoint_bound lo a.2.1 (mem_Icc.mp hx).1 (mem_Icc.mp hx).2
  refine (Nat.mul_le_mul_right (9^(6-len 6 q-3)) b).trans_eq ?_
  rw [len_cases hq,highCost,if_neg (by omega : ¬q ≥ 1000)]
  by_cases h : q<10
  · simp only [if_pos h]; rfl
  simp only [if_neg h]
  by_cases u : q<100
  · simp only [if_pos u]; rfl
  simp only [if_neg u]; rfl

theorem tailweight (q r : ℕ) :
    weights r (q%1000) ≤ 9 * coeff (vec (q%100)) (r%100) := by
  have h := trunc_bound (q:=q) (r:=r) (by decide : 2 ≤ 3)
  refine h.trans (Nat.mul_le_mul_left 9 ?_)
  unfold shortWeight
  apply Finset.sup_le
  intro y hy
  split
  next e =>
    have v := (table (q%100) (mem_range.mpr (by omega))).2.2 y hy
    change q%100*y%100=r%100 at e
    rwa [e] at v
  next => exact Nat.zero_le _

theorem priced {p r : ℕ} (hp : 0 < p)
    (sz : ∀ i < 1000, bins (Ico 1 1000) (upper p 6 (len 6)) i ≤ 2^62) :
    charge (Ico 1 1000) (upper p 6 (len 6)) (weights r) ≤ worth vec p (r%100) * 9 := by
  rw [charge_eq sz (bounded r),worth,sum_mul]
  have h : (∑ q ∈ Ico 1 1000, upper p 6 (len 6) q * weights r (q%1000)) ≤
      ∑ q ∈ Ico 1 1000, highCost p q * coeff (vec (q%100)) (r%100) * 9 := by
    apply sum_le_sum
    intro q hq
    exact (Nat.mul_le_mul (enough hp hq).2 (tailweight q r)).trans_eq (by ring)
  exact h.trans (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (le_refl _) (by decide))
    (fun _ _ _ => Nat.zero_le _))

#print axioms priced
end RecordPacking.Grid
