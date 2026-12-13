import RibbonLayers
import RibbonLink
namespace RecordPacking.Paired
open Finset OMA.S_oeis_a397260
theorem sharp_tail {m k : ℕ} (hm : 0 < m) (hk : 15 ≤ k) (hi : m < 10*10^k)
    (ends : m%100=78 ∨ m%100=98 ∨ m%100=88) :
    1000*(∑ d ∈ m.divisors.filter (fun d => d*10^7 ≤ m), digProd d) ≤
      price1000 m * 9^k := by
  by_cases small : k < 20
  · have five : m%1000%5 ≠ 0 := by omega
    have v := Smooth.transition_tail (l:=k-6) (b:=0) hm
      (by rw [show k-6+7=k+1 by omega,pow_succ']; exact hi)
      (by omega) (by decide) five (by omega)
    rw [show Smooth.ceiling 0 = 164139 by decide] at v
    have h : 345 ≤ price1000 m := by unfold price1000; split <;> decide
    apply le_trans _ (Nat.mul_le_mul_right _ h)
    have pow : 9^k=9^(k-6)*9^6 := by rw [← pow_add,Nat.sub_add_cancel (by omega : 6 ≤ k)]
    rw [pow]
    omega
  have price : ∃ R, JointRow m 10 R (Ico 10 100) ∧
      ((R ≤ 5300000000 ∧ 345 ≤ price1000 m) ∨ (R ≤ 6370000000 ∧ 405 ≤ price1000 m)) := by
    by_cases e : m%100=88
    · refine ⟨_,Ribbon.row m 88 (Or.inr rfl) (by omega),Or.inr ?_⟩
      rw [price1000, if_pos e]
      decide
    refine ⟨_,Ribbon.row m 98 (Or.inl rfl) (by omega),Or.inl ?_⟩
    rw [price1000, if_neg e]
    decide
  obtain ⟨R,row,money⟩ := price
  by_cases mid : k < 26
  · have cap := Smooth.tau26 hm (hi.le.trans (by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) mid)) (by
        intro h
        have := Nat.mod_eq_zero_of_dvd h
        omega)
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
    rw [add_comm 20] at hi ⊢
    exact middle hm hi row money cap _
      (fun d h => (Nat.mem_divisors.mp (mem_filter.mp h).1).1)
      (fun d h => (mem_filter.mp h).2)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt mid)
  rw [add_comm 26] at hi ⊢
  exact high hm hi row money _
    (fun d h => (Nat.mem_divisors.mp (mem_filter.mp h).1).1)
    (fun d h => (mem_filter.mp h).2)
#print axioms sharp_tail
end RecordPacking.Paired
