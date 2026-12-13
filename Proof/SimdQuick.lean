import SimdEdge
namespace RecordPacking.Simd
open OMA.S_oeis_a397260 Finset
set_option maxHeartbeats 1600000
set_option maxRecDepth 2500

def places (a : ℕ) :=
  if 16000≤a then 6 else if 1600≤a then 7 else if 160≤a then 8 else
  if 16≤a then 9 else if 2≤a then 10 else 11

noncomputable def direct (P a : ℕ) :=
  let t := (P+1)*1000000-1
  iter (step t (a*1000*ones+index)) pick (places a) (t*ones) ones 0

noncomputable def quick (P : ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => direct P a
  | j+1 => quick P a j + quick P (a+2^j) j

theorem thousand_short {P a : ℕ} (hi : P<16000000) (ha : 0<a) (hb : a<20000) :
    ∃ f : ℕ → ℕ, direct P a = vec 1000 f ∧
      ∀ i < 1000, Covers ((P+1)*1000000-1) (cofactor a i) (f i) := by
  let t := (P+1)*1000000-1
  have ht : t<10^14 := by unfold t; omega
  have pos (i : ℕ) (_ : i<1000) : 0<cofactor a i := by unfold cofactor; omega
  have sm (i : ℕ) (h : i<1000) : cofactor a i ≤ 20000000 := by unfold cofactor; omega
  have cut (i : ℕ) (h : i<1000) : t<10^(places a)*cofactor a i := by
    unfold t places cofactor
    split_ifs <;> norm_num <;> omega
  have hj : places a ≤ 14 := by unfold places; split_ifs <;> decide
  have z (i : ℕ) (h : i<1000) : head t (cofactor a i) (places a) = 0 := Nat.div_eq_of_lt (cut i h)
  have zero (i : ℕ) (h : i<1000) : Limit t (cofactor a i) (places a) 0 :=
    ⟨Nat.zero_le _,fun _ _ lt => False.elim (by rw [z i h] at lt; omega)⟩
  have pt : vec 1000 (fun i => digProd (head t (cofactor a i) (places a))) = ones := by
    rw [ones_eq]
    apply vec_congr
    intro i h
    rw [z i h]
    decide
  have rt : vec 1000 (fun i => remain t (cofactor a i) (places a)) = t*ones := by
    rw [constant]
    exact vec_congr (fun i h => Nat.mod_eq_of_lt (cut i h))
  have val : vec 1000 (cofactor a) = a*1000*ones+index := by rw [constant,index_eq,vec_add]; rfl
  have r := run_ok t (places a) (cofactor a) (fun _ => 0) ht hj pos sm zero
  rw [rt,pt,val,show vec 1000 (fun _ => 0)=0 by simpa using (constant 0).symm] at r
  exact r

theorem quick_ok {P a j : ℕ} {w f : ℕ → ℕ} (hp : P<16000000) (ha : 0<a)
    (endp : a+2^j≤20000) (bd : Bounds P w f) :
    ∃ h : ℕ → ℕ, quick P a j = vec 1000 h ∧ (∀ i < 1000, h i ≤ 2^j*9^14) ∧
      (∑ q ∈ Ico (a*1000) ((a+2^j)*1000), f q) ≤ 9*∑ i ∈ range 1000, h i * w i := by
  induction j generalizing a with
  | zero =>
    rw [pow_zero] at endp
    obtain ⟨h,hc,b⟩ := thousand_short hp ha (by omega : a<20000)
    rw [pow_zero,one_mul,quick]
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
    · rw [quick,x,d,vec_add]
    · intro i hi
      rw [pow_succ' 2,mul_assoc,two_mul]
      exact Nat.add_le_add (y i hi) (e i hi)
    · rw [pow_succ,show a+2^j*2=a+2^j+2^j by omega,
        ← sum_Ico_consecutive f (by omega : a*1000≤(a+2^j)*1000)
        (by omega : (a+2^j)*1000≤(a+2^j+2^j)*1000)]
      simp only [add_mul,sum_add_distrib,mul_add]
      simpa only [add_mul] using Nat.add_le_add z k

theorem quick_bill {P a j : ℕ} {w f : ℕ → ℕ} (hp : P<16000000) (ha : 0<a)
    (endp : a+2^j≤20000) (bd : Bounds P w f) (hj : j≤13) (hw : ∀ i < 1000, w i ≤ 1024) :
    (∑ q ∈ Ico (a*1000) ((a+2^j)*1000), f q) ≤ 9*dot (quick P a j) (backwards w 1000) := by
  obtain ⟨h,x,y,z⟩ := quick_ok hp ha endp bd
  have u (i : ℕ) (hi : i<1000) : h i ≤ 8192*9^14 :=
    (y i hi).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hj))
  rw [x,dot_eq _ _ u hw]
  exact z

theorem quick_single {P a j v : ℕ} {g : ℕ → ℕ} (hp : P<16000000)
    (hw : ∀ i < 1000, g i ≤ 1024) (ha : 0<a)
    (endp : a+2^j≤20000) (hj : j≤13) (h : dot (quick P a j) (backwards g 1000)=v) :
    Paid P g a (a+2^j) v := by
  refine ⟨Nat.le_add_right _ _,fun f bd => ?_⟩
  exact (quick_bill hp ha endp bd hj hw).trans_eq (congrArg (9*·) h)

#print axioms quick_single
end RecordPacking.Simd
