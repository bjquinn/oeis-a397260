import SimdRun
import SimdIndex
namespace RecordPacking.Simd
open OMA.S_oeis_a397260
set_option maxRecDepth 2000
set_option maxHeartbeats 1200000

def cofactor (a i : ℕ) := a*1000+i

noncomputable def prices (P a : ℕ) :=
  let t := (P+1)*1000000-1
  iter (step t (a*1000*ones+index)) pick 14 (t*ones) ones 0

noncomputable def pile (P : ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => prices P a
  | j+1 => pile P a j + pile P (a+2^j) j

theorem thousand {P a : ℕ} (hi : P<16000000) (ha : 0<a) (hb : a<20000) :
    ∃ f : ℕ → ℕ, prices P a = vec 1000 f ∧
      ∀ i < 1000, Covers ((P+1)*1000000-1) (cofactor a i) (f i) := by
  let t := (P+1)*1000000-1
  have ht : t<10^14 := by unfold t; omega
  have pos (i : ℕ) (_ : i<1000) : 0<cofactor a i := by unfold cofactor; omega
  have sm (i : ℕ) (h : i<1000) : cofactor a i ≤ 20000000 := by unfold cofactor; omega
  have cut (i : ℕ) (h : i<1000) : t<10^14*cofactor a i :=
    ht.trans_le (Nat.le_mul_of_pos_right _ (pos i h))
  have z (i : ℕ) (h : i<1000) : head t (cofactor a i) 14 = 0 := Nat.div_eq_of_lt (cut i h)
  have zero (i : ℕ) (h : i<1000) : Limit t (cofactor a i) 14 0 :=
    ⟨Nat.zero_le _,fun _ _ lt => False.elim (by rw [z i h] at lt; omega)⟩
  have pt : vec 1000 (fun i => digProd (head t (cofactor a i) 14)) = ones := by
    rw [ones_eq]
    apply vec_congr
    intro i h
    rw [z i h]
    decide
  have rt : vec 1000 (fun i => remain t (cofactor a i) 14) = t*ones := by
    rw [constant]
    exact vec_congr (fun i h => Nat.mod_eq_of_lt (cut i h))
  have val : vec 1000 (cofactor a) = a*1000*ones+index := by rw [constant,index_eq,vec_add]; rfl
  have r := run_ok t 14 (cofactor a) (fun _ => 0) ht (by decide) pos sm zero
  rw [rt,pt,val,show vec 1000 (fun _ => 0)=0 by simpa using (constant 0).symm] at r
  exact r

#print axioms thousand
end RecordPacking.Simd
