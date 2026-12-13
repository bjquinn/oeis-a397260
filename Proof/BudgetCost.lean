import BudgetLaw
namespace RecordPacking.Quarter
open Finset Strips Short Grid OMA.S_oeis_a397260

def Match (m p z : ℕ) : Prop :=
  3800000 ≤ m ∧ m < 5999988 ∧ m/100000=p ∧ coeff z (m%100)=worth vec p (m%100)

theorem charged {m p z : ℕ} (ht : Match m p z) (f : ℕ → ℕ)
    (good : ∀ q ∈ Ico 1 1000, via m q ≤ f q) :
    A m + (∑ q ∈ Ico 1 1025, (original p (m%100) q - f q)) ≤
      coeff z (m%100) + reserve (m%100) := by
  obtain ⟨low,high,eq,pay⟩ := ht
  have hm : 0 < m := by omega
  have lo : p*10^(0+5) ≤ m := by omega
  have hi : m < (p+1)*10^(0+5) := by omega
  have step (q : ℕ) (hq : q ∈ Ico 1 1000) :
      via m q + (original p (m%100) q - f q) ≤ original p (m%100) q := by
    have cap := term_le (l:=0) hq (by omega : 0 < p) lo hi
    rw [pow_zero,mul_one] at cap
    have := good q hq
    unfold original
    omega
  have terms := sum_le_sum step
  rw [sum_add_distrib] at terms
  let cut := fun q => original p (m%100) q - f q
  have above : (∑ q ∈ Ico 1000 1025, cut q) = 0 := by
    apply sum_eq_zero
    intro q hq
    have b := (mem_Ico.mp hq).1
    simp [cut,original,highCost,b]
  have suffix := sum_Ico_consecutive cut (by decide : 1 ≤ 1000) (by decide : 1000 ≤ 1025)
  rw [above,add_zero] at suffix
  have add : (∑ q ∈ Ico 1 1000, original p (m%100) q) ≤ worth vec p (m%100) := by
    unfold worth
    exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (le_refl _) (by decide))
      (fun _ _ _ => Nat.zero_le _)
  have a := terms.trans add
  have b := small_divisors hm (by omega)
  have d := cofactor_sum (Q:=1000) hm
  unfold cut at suffix
  rw [← suffix,pay]
  omega

theorem won {m p a k j z : ℕ} (ht : Match m p z)
    (hk : k≤2) (ha : m/100/10^k=a) (hj : j≤10)
    (pass : win p (m%100) a k (coeff z (m%100)+reserve (m%100)) j = true) :
    A m < 582*9^4 := by
  have b := charged ht (revised a k (m%100)) (fun _ hq => updated (by have := ht.1; omega) hq hk ha)
  have pay := of_decide_eq_true pass
  rw [total_eq] at pay
  have lim : 1+2^j ≤ 1025 := Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0<2) hj) 1
  have inc : (∑ q ∈ Ico 1 (1+2^j), (original p (m%100) q - revised a k (m%100) q)) ≤
      ∑ q ∈ Ico 1 1025, (original p (m%100) q - revised a k (m%100) q) :=
    sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (le_refl _) lim) (fun _ _ _ => Nat.zero_le _)
  omega

#print axioms charged
#print axioms won
end RecordPacking.Quarter
