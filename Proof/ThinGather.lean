import ThinRun
namespace RecordPacking.Thin
open OMA.S_oeis_a397260 Simd Finset
set_option maxHeartbeats 2300000
variable (W : ℕ)

noncomputable def direct (P a : ℕ) :=
  let t := (P+1)*W-1
  iter (step W t (a*1000*ones+index)) pick (places a) (t*ones) ones 0

theorem thousand_short (hW : W≤1000000) {P a : ℕ} (hi : P<16000000) (ha : 0<a) (hb : a<20000) :
    ∃ f : ℕ → ℕ, direct W P a = vec 1000 f ∧
      ∀ i < 1000, Covers W ((P+1)*W-1) (cofactor a i) (f i) := by
  let t := (P+1)*W-1
  have win := Nat.mul_le_mul_left (P+1) hW
  have ht : t<10^14 := by unfold t; omega
  have pos (i : ℕ) (_ : i<1000) : 0<cofactor a i := by unfold cofactor; omega
  have sm (i : ℕ) (h : i<1000) : cofactor a i ≤ 20000000 := by unfold cofactor; omega
  have cut (i : ℕ) (h : i<1000) : t<10^(places a)*cofactor a i := by
    unfold t places cofactor
    split_ifs <;> norm_num <;> omega
  have hj : places a ≤ 14 := by unfold places; split_ifs <;> decide
  have z (i : ℕ) (h : i<1000) : head t (cofactor a i) (places a) = 0 := Nat.div_eq_of_lt (cut i h)
  have zero (i : ℕ) (h : i<1000) : Limit W t (cofactor a i) (places a) 0 :=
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
  have r := run_ok W hW t (places a) (cofactor a) (fun _ => 0) ht hj pos sm zero
  rw [rt,pt,val,show vec 1000 (fun _ => 0)=0 by simpa using (constant 0).symm] at r
  exact r

noncomputable def first (p : ℕ) :=
  let t := (p+1)*W-1
  iter (step W t (1000+index)) pick 14 (t*ones) ones 0

noncomputable def gather (p n : ℕ) :=
  Nat.rec (motive:=fun _ => ℕ) (first W p)
    (fun a z => z + direct W p (a+1)) n

def unit (i : ℕ) := if i=0 then 1000 else i

theorem begin_ok (hW : W≤1000000) {P : ℕ} (hp : P<16000000) :
    ∃ f : ℕ → ℕ, first W P = vec 1000 f ∧
      ∀ i < 1000, Covers W ((P+1)*W-1) (unit i) (f i) := by
  let t := (P+1)*W-1
  have win := Nat.mul_le_mul_left (P+1) hW
  have ht : t<10^14 := by unfold t; omega
  have pos (i : ℕ) (_ : i<1000) : 0<unit i := by unfold unit; split <;> omega
  have sm (i : ℕ) (h : i<1000) : unit i ≤ 20000000 := by unfold unit; split <;> omega
  have cut (i : ℕ) (h : i<1000) : t<10^14*unit i :=
    ht.trans_le (Nat.le_mul_of_pos_right _ (pos i h))
  have z (i : ℕ) (h : i<1000) : head t (unit i) 14 = 0 := Nat.div_eq_of_lt (cut i h)
  have zero (i : ℕ) (h : i<1000) : Limit W t (unit i) 14 0 :=
    ⟨Nat.zero_le _,fun _ _ lt => False.elim (by rw [z i h] at lt; omega)⟩
  have pt : vec 1000 (fun i => digProd (head t (unit i) 14)) = ones := by
    rw [ones_eq]
    apply vec_congr
    intro i h
    rw [z i h]
    decide
  have rt : vec 1000 (fun i => remain t (unit i) 14) = t*ones := by
    rw [constant]
    exact vec_congr (fun i h => Nat.mod_eq_of_lt (cut i h))
  have val : vec 1000 unit = 1000+index := by
    rw [index_eq]
    conv => lhs; rw [vec]
    conv => rhs; arg 2; rw [vec]
    have a : (fun i => unit (i+1)) = fun i => i+1 := by
      funext i; simp [unit]
    rw [a,zero_add,show unit 0 = 1000 by decide]
  have r := run_ok W hW t 14 unit (fun _ => 0) ht (by decide) pos sm zero
  rw [rt,pt,val,show vec 1000 (fun _ => 0)=0 by simpa using (constant 0).symm] at r
  exact r

def Billed (P : ℕ) (f w : ℕ → ℕ) :=
  ∀ q, 0<q → q<20000000 → ∀ v, Covers W ((P+1)*W-1) q v → f q ≤ v*w (q%1000)

theorem gather_ok (hW : W≤1000000) {P n : ℕ} (hp : P<16000000) (hn : n<200) :
    ∃ g : ℕ → ℕ, gather W P n = vec 1000 g ∧ (∀ i < 1000, g i ≤ (n+1)*9^14) ∧
      ∀ f w, Billed W P f w →
      (∑ q ∈ Ico 1 ((n+1)*1000), f q) ≤ ∑ i ∈ range 1000, g i*w i := by
  induction n with
  | zero =>
    obtain ⟨g,h,b⟩ := begin_ok W hW hp
    refine ⟨g,h,fun i hi => by simpa using (b i hi).1,?_⟩
    intro f w bd
    have a (i : ℕ) (hi : i ∈ Ico 1 1000) : f i ≤ g i*w i := by
      obtain ⟨l,r⟩ := mem_Ico.mp hi
      have u := b i r
      rw [unit,if_neg (by omega)] at u
      simpa only [Nat.mod_eq_of_lt r] using bd i l (by omega) _ u
    refine (sum_le_sum a).trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _))
    intro i hi
    exact mem_range.mpr (mem_Ico.mp hi).2
  | succ n ih =>
    obtain ⟨g,h,b,ok⟩ := ih (by omega)
    obtain ⟨l,h1,b1⟩ := thousand_short W hW hp (by omega : 0<n+1) (by omega)
    refine ⟨fun i => g i+l i,?_,?_,?_⟩
    · change gather W P n + direct W P (n+1) = _
      rw [h,h1,vec_add]
    · intro i hi
      rw [add_mul (n+1) 1,one_mul]
      exact Nat.add_le_add (b i hi) (b1 i hi).1
    intro f w bd
    have m : (∑ q ∈ Ico ((n+1)*1000) ((n+1+1)*1000), f q) ≤
        ∑ i ∈ range 1000, l i*w i := by
      rw [sum_Ico_eq_sum_range,show (n+1+1)*1000-(n+1)*1000=1000 by omega]
      apply sum_le_sum
      intro i hi
      have s := mem_range.mp hi
      have u := bd (cofactor (n+1) i) (by unfold cofactor; omega)
        (by unfold cofactor; omega) _ (b1 i s)
      rw [show cofactor (n+1) i % 1000 = i by unfold cofactor; omega] at u
      simpa only [cofactor,add_comm] using u
    rw [← sum_Ico_consecutive f (by omega : 1≤(n+1)*1000)
      (by omega : (n+1)*1000 ≤ (n+1+1)*1000)]
    simp only [add_mul,sum_add_distrib]
    simpa only [add_mul] using Nat.add_le_add (ok f w bd) m

#print axioms gather_ok
end RecordPacking.Thin
