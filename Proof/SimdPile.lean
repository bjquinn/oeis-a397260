import SimdThousand
import SimdDot
namespace RecordPacking.Simd
open OMA.S_oeis_a397260 Finset
set_option maxHeartbeats 1200000

def Bounds (P : ℕ) (w f : ℕ → ℕ) :=
  ∀ q, 1000≤q → q<20000000 → ∀ v, Covers ((P+1)*1000000-1) q v → f q ≤ 9*v*w (q%1000)

theorem pile_ok {P a j : ℕ} {w f : ℕ → ℕ} (hp : P<16000000) (ha : 0<a)
    (endp : a+2^j≤20000) (bd : Bounds P w f) :
    ∃ h : ℕ → ℕ, pile P a j = vec 1000 h ∧ (∀ i < 1000, h i ≤ 2^j*9^14) ∧
      (∑ q ∈ Ico (a*1000) ((a+2^j)*1000), f q) ≤ 9*∑ i ∈ range 1000, h i * w i := by
  induction j generalizing a with
  | zero =>
    rw [pow_zero] at endp
    obtain ⟨h,hc,b⟩ := thousand hp ha (by omega : a<20000)
    rw [pow_zero,one_mul,pile]
    refine ⟨h,hc,fun i hi => (b i hi).1,?_⟩
    rw [sum_Ico_eq_sum_range,show (a+1)*1000-a*1000=1000 by omega,mul_sum]
    apply sum_le_sum
    intro i hi
    have h' := mem_range.mp hi
    have v := bd (cofactor a i) (by unfold cofactor; omega) (by unfold cofactor; omega) _ (b i h')
    rw [show cofactor a i%1000=i by unfold cofactor; omega,mul_assoc] at v
    simpa only [cofactor,add_comm] using v
  | succ j ih =>
    rw [pow_succ,show a+2^j*2=a+2^j+2^j by omega] at endp
    have hj : 0 < (2:ℕ)^j := by positivity
    obtain ⟨h,x,y,z⟩ := ih ha (by omega)
    obtain ⟨l,d,e,k⟩ := ih (a:=a+2^j) (by omega) endp
    refine ⟨fun i => h i + l i,?_,?_,?_⟩
    · rw [pile,x,d,vec_add]
    · intro i hi
      rw [pow_succ' 2,mul_assoc,two_mul]
      exact Nat.add_le_add (y i hi) (e i hi)
    · rw [pow_succ,show a+2^j*2=a+2^j+2^j by omega,
        ← sum_Ico_consecutive f (by omega : a*1000≤(a+2^j)*1000)
        (by omega : (a+2^j)*1000≤(a+2^j+2^j)*1000)]
      simp only [add_mul,sum_add_distrib,mul_add]
      simpa only [add_mul] using Nat.add_le_add z k

theorem bill {P a j : ℕ} {w f : ℕ → ℕ} (hp : P<16000000) (ha : 0<a)
    (endp : a+2^j≤20000) (bd : Bounds P w f) (hj : j≤13) (hw : ∀ i < 1000, w i ≤ 1024) :
    (∑ q ∈ Ico (a*1000) ((a+2^j)*1000), f q) ≤ 9*dot (pile P a j) (backwards w 1000) := by
  obtain ⟨h,x,y,z⟩ := pile_ok hp ha endp bd
  have u (i : ℕ) (hi : i<1000) : h i ≤ 8192*9^14 :=
    (y i hi).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hj))
  rw [x,dot_eq _ _ u hw]
  exact z

#print axioms bill
end RecordPacking.Simd
