import ThinGather
namespace RecordPacking.Thin
open Finset OMA.S_oeis_a397260 Short Matrix
set_option maxHeartbeats 2200000

theorem interval {m p u d : ℕ} (hp : p=m/10^(u+d)) :
    (p+1)*10^d-1-(10^d-1) ≤ m/10^u ∧ m/10^u ≤ (p+1)*10^d-1 := by
  rw [pow_add,← Nat.div_div_eq_div_mul] at hp
  have z : 0<10^d := by positivity
  have a := (Nat.le_div_iff_mul_le z).mp hp.le
  have b := (Nat.div_lt_iff_lt_mul z).mp (show m/10^u/10^d<p+1 by omega)
  rw [add_mul,one_mul] at b ⊢
  omega

theorem paid {m p d l : ℕ} (hp : p=m/10^(l+2+d)) (lowm : 200000000≤m) :
    Billed (10^d) p (fun q => if q<200000 then via m q else 0)
      (fun i => weights (i%100) (m%100) * 9^l) := by
  intro q hq _ v hv
  have a := hv.2 (m/10^(l+2)) (interval hp).1 (interval hp).2
  have lead : digProd (m/q/100) ≤ v*9^l := by
    refine (digProd_suffix_bound (m/q/100) l).trans (Nat.mul_le_mul_right _ ?_)
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm q,
      mul_comm 100,show (100:ℕ)=10^2 by decide,← pow_add,← Nat.div_div_eq_div_mul]
    exact a
  dsimp only
  split
  next small =>
    unfold via
    split
    next hd =>
      have eq := Nat.mul_div_cancel' hd
      have low : 10^2 ≤ m/q := by
        rw [Nat.le_div_iff_mul_le hq]
        omega
      have h := (Grid.table (q%100) (mem_range.mpr (by omega))).2.2
        (m/q%100) (mem_range.mpr (by omega))
      rw [Nat.mod_mul_mod,Nat.mul_mod_mod,eq] at h
      rw [chunk_spec 2 (m/q) low,show q%1000%100=q%100 by omega]
      exact (Nat.mul_le_mul lead h).trans_eq (by unfold weights; ring)
    next => exact Nat.zero_le _
  next => exact Nat.zero_le _

theorem small_head {m p d l n t : ℕ} (hp : p=m/10^(l+2+d)) (lowm : 200000000≤m) (hs : p<16000000)
    (hd : d≤6) (hn : n<200) (h : read (failures (gather (10^d) p n) t) (m%100) = 0) :
    (∑ q ∈ Ico 1 ((n+1)*1000), via m q) < t*9^l := by
  obtain ⟨g,hg,b,z⟩ := gather_ok (10^d)
    (Nat.pow_le_pow_right (by decide : 0<10) hd) hs hn
  rw [hg] at h
  have ht := cleared (by omega : m%100<100)
    (fun i hi => (b i hi).trans (Nat.mul_le_mul_right _ (by omega : n+1 ≤ 200))) h
  refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right ht (by positivity : 0<9^l))
  have x := z _ _ (paid hp lowm)
  rw [Matrix.cost,sum_mul]
  simp only [mul_assoc]
  refine le_trans ?_ x
  apply sum_le_sum
  intro i hi
  have := (mem_Ico.mp hi).2
  rw [if_pos (by omega : i<200000)]


theorem paid3 {w : ℕ → ℕ} {m p d l : ℕ} (hp : p=m/10^(l+3+d)) (lowm : 200000000≤m) (hw : Simd.Safe (m%1000) w) :
    Billed (10^d) p (fun q => if q<200000 then via m q else 0)
      (fun i => w i * 9^l) := by
  intro q hq _ v hv
  have a := hv.2 (m/10^(l+3)) (interval hp).1 (interval hp).2
  have lead : digProd (m/q/1000) ≤ v*9^l := by
    refine (digProd_suffix_bound (m/q/1000) l).trans (Nat.mul_le_mul_right _ ?_)
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm q,
      mul_comm 1000,show (1000:ℕ)=10^3 by decide,← pow_add,← Nat.div_div_eq_div_mul]
    exact a
  dsimp only
  split
  next small =>
    unfold via
    split
    next hd =>
      have eq := Nat.mul_div_cancel' hd
      have low : 10^3 ≤ m/q := by
        rw [Nat.le_div_iff_mul_le hq]
        omega
      have h := hw q (m/q%1000) (by omega) (by rw [Nat.mul_mod_mod,eq])
      rw [chunk_spec 3 (m/q) low]
      exact (Nat.mul_le_mul lead h).trans_eq (by ring)
    next => exact Nat.zero_le _
  next => exact Nat.zero_le _

theorem small_three {w : ℕ → ℕ} {m p d l n t : ℕ} (hp : p=m/10^(l+3+d)) (lowm : 200000000≤m) (hs : p<16000000)
    (hd : d≤6) (hn : n<200) (hw : Simd.Safe (m%1000) w) (bd : ∀ i<1000, w i ≤ 1024)
    (h : Simd.dot (gather (10^d) p n) (Simd.backwards w 1000)<t) :
    (∑ q ∈ Ico 1 ((n+1)*1000), via m q) < t*9^l := by
  obtain ⟨g,hg,b,z⟩ := gather_ok (10^d)
    (Nat.pow_le_pow_right (by decide : 0<10) hd) hs hn
  rw [hg,Simd.dot_eq g w (fun i hi => (b i hi).trans (Nat.mul_le_mul_right _ (by omega))) bd] at h
  refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right h (by positivity : 0<9^l))
  have x := z _ _ (paid3 hp lowm hw)
  rw [sum_mul]
  simp only [mul_assoc]
  refine le_trans ?_ x
  apply sum_le_sum
  intro i hi
  have := (mem_Ico.mp hi).2
  rw [if_pos (by omega : i<200000)]


#print axioms small_head
#print axioms small_three
end RecordPacking.Thin