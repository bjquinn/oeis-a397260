import BlocksEight
namespace RecordPacking.Window
open Finset Short Strips OMA.S_oeis_a397260 Short.Fixed.Frontier.Link

def rate (P r c q : ℕ) :=
  (window P).sup (fun p => Short.Fixed.allowance p r c (skip p r c) q)

def Suitable (r : ℕ) (f : ℕ → ℕ) :=
  r%8≠0 ∧ r%5≠0 ∧ ∀ a ∈ range 1000, suffixOK a r (f a)

theorem rate_cap {P r c q u v : ℕ} {f : ℕ → ℕ} (hs : Suitable r f)
    (lo : ∀ p ∈ window P, u ≤ p/q) (hi : ∀ p ∈ window P, p/q ≤ v) :
    rate P r c q ≤ 9*peak 7 u v * f (q%1000) := by
  obtain ⟨r8,r5,tab⟩ := hs
  unfold rate
  apply Finset.sup_le
  intro p hp
  have h := peak_ok 7 (lo p hp) (hi p hp)
  unfold Short.Fixed.allowance
  apply Finset.sup_le
  intro y hy
  have small := mem_range.mp hy
  split
  next e =>
    have b := weight_ok (a:=q%1000) small (by rw [Nat.mod_mul_mod]; exact e)
      r8 r5 (tab _ (mem_range.mpr (by omega)))
    have ub : (if q*(p/q+1)=c*10^12 ∧ q*(10^3-y) ≤ skip p r c then 8 else 9) ≤ (9:ℕ) := by
      split <;> decide
    exact Nat.mul_le_mul (Nat.mul_le_mul ub h) b
  next => exact Nat.zero_le _

theorem first_bill {P r c : ℕ} {f : ℕ → ℕ} (hs : Suitable r f) :
    (∑ q ∈ Ico 1 20000, rate P r c q) ≤ total (firstBill P f) 1 15 := by
  rw [total_eq]
  have b (q : ℕ) (hq : q ∈ Ico 1 20000) : rate P r c q ≤ firstBill P f q := by
    rw [firstBill,if_pos (mem_Ico.mp hq).2]
    have h : rate P r c q ≤ 9*peak 7 (P*1000000/q) (((P+1)*1000000-1)/q)*f (q%1000) :=
      rate_cap hs (fun p hp => Nat.div_le_div_right (mem_Ico.mp hp).1)
        (fun p hp => Nat.div_le_div_right (Nat.le_sub_one_of_lt (mem_Ico.mp hp).2))
    apply h.trans
    dsimp only [fullTerm]
    split
    next e => rw [e,mul_zero]
    next => exact le_rfl
  exact (sum_le_sum b).trans (sum_le_sum_of_subset_of_nonneg
    (Ico_subset_Ico (le_refl _) (by decide)) (fun _ _ _ => Nat.zero_le _))

theorem group_weights {h d : ℕ} (f : ℕ → ℕ) (a : ℕ) (hd : d*h=1000)
    (hh : h≤128) (pos : 0 < d) :
    (∑ q ∈ Ico (a*h) ((a+1)*h), f (q%1000)) = localSum h f (a%d) := by
  rw [sum_Ico_eq_sum_range,show (a+1)*h-a*h=h by rw [add_mul,one_mul]; omega]
  rw [localSum,total_eq,← sum_filter]
  have iv : (Ico (0:ℕ) (0+2^7)).filter (fun i => i<h) = range h := by
    ext i
    simp only [mem_filter,mem_Ico,mem_range]
    omega
  rw [iv]
  apply sum_congr rfl
  intro i hi
  have u : a%d*h+i < 1000 := by
    have l := Nat.mul_le_mul_right h (Nat.succ_le_of_lt (Nat.mod_lt a pos))
    rw [Nat.succ_mul,hd] at l
    have := mem_range.mp hi
    omega
  rw [← Nat.mod_add_mod,← hd,Nat.mul_mod_mul_right,hd,Nat.mod_eq_of_lt u]

theorem grouped {a b h : ℕ} (f g : ℕ → ℕ) (ab : a ≤ b)
    (ok : ∀ i ∈ Ico a b, (∑ q ∈ Ico (i*h) ((i+1)*h), f q) ≤ g i) :
    (∑ q ∈ Ico (a*h) (b*h), f q) ≤ ∑ i ∈ Ico a b, g i := by
  induction b, ab using Nat.le_induction with
  | base => simp
  | succ b ab ih =>
    rw [← sum_Ico_consecutive f (Nat.mul_le_mul_right h ab)
      (Nat.mul_le_mul_right h (Nat.le_succ b)),sum_Ico_succ_top ab]
    exact Nat.add_le_add (ih (fun i hi => ok i (Ico_subset_Ico (le_refl _) (Nat.le_succ b) hi)))
      (ok b (mem_Ico.mpr ⟨ab,Nat.lt_succ_self b⟩))

theorem group_price {P r c h d a b j : ℕ} {f g : ℕ → ℕ} (hs : Suitable r f)
    (hd : d*h=1000) (hh : h≤128) (pos : 0 < d) (start : 0<a*h)
    (ab : a≤b) (size : b≤a+2^j) (cert : ∀ i ∈ range d, localSum h f i = g i) :
    (∑ q ∈ Ico (a*h) (b*h), rate P r c q) ≤ total (groupBill P h d b g) a j := by
  rw [total_eq]
  refine le_trans (grouped _ (groupBill P h d b g) ab ?_)
    (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (le_refl _) size) (fun _ _ _ => Nat.zero_le _))
  intro i hi
  have low := start.trans_le (Nat.mul_le_mul_right h (mem_Ico.mp hi).1)
  have term' (q : ℕ) (hq : q ∈ Ico (i*h) ((i+1)*h)) :
      rate P r c q ≤ groupTop P h i * f (q%1000) := by
    obtain ⟨l,u⟩ := mem_Ico.mp hq
    apply rate_cap hs
    · intro p hp
      exact Nat.div_le_div (mem_Ico.mp hp).1 (by omega) (by omega)
    · intro p hp
      exact Nat.div_le_div (Nat.le_sub_one_of_lt (mem_Ico.mp hp).2) l low.ne'
  rw [groupBill,if_pos (mem_Ico.mp hi).2,← cert _ (mem_range.mpr (Nat.mod_lt i pos)),
    ← group_weights f i hd hh pos,mul_sum]
  exact sum_le_sum term'

#print axioms first_bill
#print axioms group_price
end RecordPacking.Window
