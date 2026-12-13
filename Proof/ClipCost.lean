import ClipTail
import ClipDot
namespace RecordPacking.Quarter.Last
open Grid (vec)
open Seven (threshold rise rescue raw direct_bound)
open Finset Strips Short DoubleGrid OMA.S_oeis_a397260

def Match (m p z : ℕ) : Prop :=
  135000000 ≤ m ∧ m < 159999996 ∧ m/1000000=p ∧ coeff z (m%100)=amount p (m%100)

def fee (p r q : ℕ) := price p r q * 9

set_option maxRecDepth 4096 in
theorem charged {m p a k z : ℕ} (ht : Match m p z) (hk : k≤3) (ha : m/100/10^k=a) :
    A m + (∑ q ∈ Ico 1 2049, saving p (m%100) a k q) ≤
      coeff z (m%100) * 9 + 18900000 := by
  obtain ⟨low,upper,eq,pay⟩ := ht
  have hm : 0<m := by omega
  have lo : p*10^(1+5) ≤ m := by omega
  have hi : m < (p+1)*10^(1+5) := by omega
  have step (q : ℕ) (hq : q ∈ Ico 1 2000) :
      (via m q - 14500) + saving p (m%100) a k q ≤ fee p (m%100) q := by
    have c := term_le (l:=1) hq (by omega : 2 ≤ p) lo hi
    rw [pow_one] at c
    have good : via m q ≤ (if k=0 then raw (a*100+m%100) q else if k=3 then DoubleGrid.high a q * coeff (vec (q%100)) (m%100) else revised a k (m%100) q) := by
      split
      next h =>
        subst k
        rw [pow_zero,Nat.div_one] at ha
        rw [show a*100+m%100=m by omega]
        exact direct_bound _ _
      next =>
        split
        next h =>
          subst k
          rw [Nat.div_div_eq_div_mul] at ha
          change m/100000=a at ha
          have lowA : a*100000 ≤ m := by rw [← ha]; exact Nat.div_mul_le_self _ _
          have highA : m < (a+1)*100000 := by rw [← Nat.div_lt_iff_lt_mul (by decide),ha]; omega
          have v := term_le (l:=0) (p:=a) (m:=m) hq (by omega) lowA highA
          rwa [pow_zero,mul_one] at v
        next => exact Next.updated (by omega) hq (by omega) ha
    unfold saving fee price
    dsimp only
    split <;> omega
  have terms := sum_le_sum step
  rw [sum_add_distrib] at terms
  have above : (∑ q ∈ Ico 2000 2049, saving p (m%100) a k q) = 0 := by
    apply sum_eq_zero
    intro q hq
    have b := (mem_Ico.mp hq).1
    simp [saving,DoubleGrid.high,b]
  have suff := sum_Ico_consecutive (saving p (m%100) a k) (by decide : 1 ≤ 2000) (by decide : 2000 ≤ 2049)
  rw [above,add_zero] at suff
  have add : (∑ q ∈ Ico 1 2000, fee p (m%100) q) ≤ amount p (m%100) * 9 := by
    unfold amount fee
    rw [sum_mul]
    exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (le_refl _) (by decide))
      (fun _ _ _ => Nat.zero_le _)
  have d := final_cost hm (by omega)
  have h := terms.trans add
  rw [← suff,pay]
  omega

theorem won {m p a k j z t : ℕ} (ht : Match m p z)
    (hk : k≤3) (ha : m/100/10^k=a) (hj : j≤11) (ht' : t ≤ threshold m)
    (pass : win p (m%100) a k (coeff z (m%100)*9+18900000) t j = true) :
    A m < threshold m := by
  have b := charged ht hk ha
  have pay := of_decide_eq_true pass
  rw [total_eq] at pay
  have lim : 1+2^j ≤ 2049 := Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0<2) hj) 1
  have inc : (∑ q ∈ Ico 1 (1+2^j), saving p (m%100) a k q) ≤
      ∑ q ∈ Ico 1 2049, saving p (m%100) a k q :=
    sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (le_refl _) lim) (fun _ _ _ => Nat.zero_le _)
  omega

#print axioms charged
#print axioms won
end RecordPacking.Quarter.Last
