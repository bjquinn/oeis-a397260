import ClipCost
namespace RecordPacking.Quarter.Last
open Grid (vec)
open Seven (threshold rise rescue raw direct_bound)
open Finset Strips Short DoubleGrid OMA.S_oeis_a397260

theorem finer {m p a k z : ℕ} (ht : Match m p z) (hk : k≤3) (ha : m/100/10^k=a)
    (pass : inspect p (m%100) a (coeff z (m%100)*9+18900000) k = true) :
    A m < threshold m := by
  have lo := ht.1
  have hi := ht.2.1
  induction k generalizing a with
  | zero =>
    have e : a*100+m%100=m := by rw [pow_zero,Nat.div_one] at ha; omega
    simp only [inspect,e,Bool.or_eq_true,decide_eq_true_eq] at pass
    rcases pass with (((((bad|t)|t)|t)|t)|t)|t
    · omega
    · exact won ht hk ha (by decide) le_rfl t
    · exact won ht hk ha (by decide) le_rfl t
    · exact won ht hk ha (by decide) le_rfl t
    · exact won ht hk ha (by decide) le_rfl t
    · exact won ht hk ha (by decide) le_rfl t
    · exact rescue (by omega) (by omega) t
  | succ k ih =>
    have pos : 0 < (10:ℕ)^(k+1) := by positivity
    have lb : a*10^(k+1)*100 ≤ m := by
      rw [← Nat.le_div_iff_mul_le (by decide),← Nat.le_div_iff_mul_le pos,ha]
    have ub : m < (a+1)*10^(k+1)*100 := by
      rw [← Nat.div_lt_iff_lt_mul (by decide),← Nat.div_lt_iff_lt_mul pos,ha]
      omega
    simp only [inspect,Bool.or_eq_true,decide_eq_true_eq] at pass
    rcases pass with (((bad|t)|t)|t)|all
    · omega
    · exact won ht hk ha (by decide) (rise lb) t
    · exact won ht hk ha (by decide) (rise lb) t
    · exact won ht hk ha (by decide) (rise lb) t
    have eq : m/100/10^k/10=a := by rw [Nat.div_div_eq_div_mul,← pow_succ,ha]
    have bit := List.all_eq_true.mp all (m/100/10^k%10) (List.mem_range.mpr (by omega))
    exact ih (by omega) (by omega) bit

theorem verified {m p : ℕ} (low : 135000000 ≤ m) (hi : m < 159999996)
    (ep : m/1000000=p) (h : Passed p) : A m < threshold m := by
  obtain ⟨z,hz⟩ := h
  rw [batch,Bool.and_eq_true,decide_eq_true_eq] at hz
  obtain ⟨⟨safe,rfl⟩,all⟩ := hz
  have ht : Match m p (lump p) :=
    ⟨low,hi,ep,recover (by omega) safe⟩
  have r := List.all_eq_true.mp all (m%100) (List.mem_range.mpr (by omega))
  simp only [checkRow,Bool.or_eq_true,decide_eq_true_eq] at r
  rcases r with done|subs
  · have u := charged (k:=0) ht (by decide) rfl
    have a : p*1000000 ≤ m := by omega
    exact (Nat.le_add_right _ _).trans_lt (u.trans_lt (done.trans_le (rise a)))
  have b := List.all_eq_true.mp subs (m/100/10^3%10) (List.mem_range.mpr (by omega))
  exact finer ht (by decide) (by omega) b

#print axioms finer
#print axioms verified
end RecordPacking.Quarter.Last
