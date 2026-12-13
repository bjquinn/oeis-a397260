import SimdPile
import NextPay
namespace RecordPacking.Simd
open Window Short Short.Fixed.Frontier.Link OMA.S_oeis_a397260 Finset Strips

def Safe (r : ℕ) (g : ℕ → ℕ) :=
  ∀ q y, y<1000 → q*y%1000=r → chunk 3 y ≤ g (q%1000)

theorem safe_of {r : ℕ} {g : ℕ → ℕ} (h : Suitable r g) : Safe r g := by
  intro q y hy hq
  exact weight_ok (a:=q%1000) hy (by rw [Nat.mod_mul_mod]; exact hq)
    h.1 h.2.1 (h.2.2 _ (mem_range.mpr (by omega)))

theorem spend_weight {P r c q v : ℕ} {g : ℕ → ℕ}
    (h : Safe r g) (b : ∀ p ∈ window P, digProd (p/q) ≤ v) :
    rate P r c q ≤ 9*v*g (q%1000) := by
  unfold rate
  apply Finset.sup_le
  intro p hp
  unfold Short.Fixed.allowance
  apply Finset.sup_le
  intro y hy
  split
  next e =>
    have ub : (if q*(p/q+1)=c*10^12 ∧ q*(10^3-y) ≤ skip p r c then 8 else 9) ≤ (9:ℕ) := by
      split <;> decide
    exact Nat.mul_le_mul (Nat.mul_le_mul ub (b p hp)) (h q y (mem_range.mp hy) e)
  next => exact Nat.zero_le _

theorem safe_rate {P r c : ℕ} {g : ℕ → ℕ}
    (h : Safe r g) : Bounds P g (rate P r c) := by
  intro q _ _ v b
  apply spend_weight h
  intro p hp
  obtain ⟨l,u⟩ := mem_Ico.mp hp
  exact b.2 p (by omega) (by omega)

def Paid (P : ℕ) (g : ℕ → ℕ) (a b v : ℕ) : Prop :=
  a≤b ∧ ∀ f, Bounds P g f → (∑ q ∈ Ico (a*1000) (b*1000), f q) ≤ 9*v

theorem single {P a j v : ℕ} {g : ℕ → ℕ} (hp : P<16000000)
    (hw : ∀ i < 1000, g i ≤ 1024) (ha : 0<a)
    (endp : a+2^j≤20000) (hj : j≤13) (h : dot (pile P a j) (backwards g 1000)=v) :
    Paid P g a (a+2^j) v := by
  refine ⟨Nat.le_add_right _ _,fun f bd => ?_⟩
  exact (bill hp ha endp bd hj hw).trans_eq (congrArg (9*·) h)

theorem combine {P a b c v u : ℕ} {g : ℕ → ℕ} (l : Paid P g a b v) (r : Paid P g b c u) :
    Paid P g a c (v+u) := by
  refine ⟨l.1.trans r.1,fun f bd => ?_⟩
  rw [← sum_Ico_consecutive f (Nat.mul_le_mul_right 1000 l.1) (Nat.mul_le_mul_right 1000 r.1),mul_add]
  exact Nat.add_le_add (l.2 _ bd) (r.2 _ bd)

def early (P : ℕ) (g : ℕ → ℕ) (q : ℕ) := if q<1000 then fullTerm P g q else 0

theorem early_le {P r c : ℕ} {g : ℕ → ℕ} (hs : Safe r g) :
    (∑ q ∈ Ico 1 1000, rate P r c q) ≤ total (early P g) 1 10 := by
  rw [total_eq]
  have b (q : ℕ) (hq : q ∈ Ico 1 1000) : rate P r c q ≤ early P g q := by
    rw [early,if_pos (mem_Ico.mp hq).2]
    have h : rate P r c q ≤ 9*peak 7 (P*1000000/q) (((P+1)*1000000-1)/q)*g (q%1000) :=
      spend_weight hs (fun p hp => peak_ok 7 (Nat.div_le_div_right (mem_Ico.mp hp).1)
        (Nat.div_le_div_right (Nat.le_sub_one_of_lt (mem_Ico.mp hp).2)))
    apply h.trans
    dsimp only [fullTerm]
    split
    next e => rw [e,mul_zero]
    next => exact le_rfl
  exact (sum_le_sum b).trans (sum_le_sum_of_subset_of_nonneg
    (Ico_subset_Ico (le_refl _) (by decide)) (fun _ _ _ => Nat.zero_le _))

#print axioms safe_rate
#print axioms combine
#print axioms single
#print axioms early_le
end RecordPacking.Simd
