import BudgetCost
namespace RecordPacking.Quarter
open Finset Strips Short Grid OMA.S_oeis_a397260

theorem finer {m p a k z : ℕ} (ht : Match m p z) (hk : k≤2) (ha : m/100/10^k=a)
    (pass : fine p (m%100) a (coeff z (m%100)+reserve (m%100)) k = true) :
    A m < 582*9^4 := by
  induction k generalizing a with
  | zero =>
    simp only [fine,Bool.or_eq_true,decide_eq_true_eq] at pass
    rcases pass with ((((bad|t)|t)|t)|t)|t
    · have := ht.2.1
      rw [pow_zero,Nat.div_one] at ha
      omega
    · exact won ht hk ha (by decide) t
    · exact won ht hk ha (by decide) t
    · exact won ht hk ha (by decide) t
    · exact won ht hk ha (by decide) t
    · exact won ht hk ha (by decide) t
  | succ k ih =>
    rw [fine,Bool.or_eq_true] at pass
    rcases pass with t|all
    · exact won ht hk ha (by decide) t
    have eq : m/100/10^k/10=a := by rw [Nat.div_div_eq_div_mul,← pow_succ,ha]
    have bit := List.all_eq_true.mp all (m/100/10^k%10) (List.mem_range.mpr (by omega))
    exact ih (by omega) (by omega) bit

theorem verified {m p : ℕ} (low : 3800000 ≤ m) (hi : m < 5999988)
    (ep : m/100000=p) (h : Passed p) : A m < 582*9^4 := by
  obtain ⟨z,hz⟩ := h
  rw [batch,Bool.and_eq_true,decide_eq_true_eq] at hz
  obtain ⟨⟨safe,rfl⟩,all⟩ := hz
  have ht : Match m p (big vec p) :=
    ⟨low,hi,ep,exact_price (by omega) safe⟩
  have r := List.all_eq_true.mp all (m%100) (List.mem_range.mpr (by omega))
  simp only [pocket,Bool.or_eq_true,decide_eq_true_eq] at r
  rcases r with done|subs
  · have u := charged ht (via m) (fun _ _ => le_rfl)
    exact (Nat.le_add_right _ _).trans_lt (u.trans_lt done)
  have b := List.all_eq_true.mp subs (m/100/10^2%10) (List.mem_range.mpr (by omega))
  exact finer ht (by decide) (by omega) b

#print axioms finer
#print axioms verified
end RecordPacking.Quarter
