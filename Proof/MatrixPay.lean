import MatrixFirst
import MatrixVec
namespace RecordPacking.Matrix
open Finset OMA.S_oeis_a397260 Short
set_option maxHeartbeats 2000000

theorem paid {m p l : ℕ} (hp : p=m/10^(l+8)) (pos : 0<p) :
    Billed p (fun q => if q<200000 then via m q else 0)
      (fun i => weights (i%100) (m%100) * 9^l) := by
  intro q hq _ v hv
  have u : p = m/10^(l+2)/1000000 := by
    rw [Nat.div_div_eq_div_mul,show (1000000:ℕ)=10^6 by decide,← pow_add]
    exact hp
  have a := hv.2 (m/10^(l+2)) (by omega) (by omega)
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
        have r := (Nat.le_div_iff_mul_le (by positivity : 0<10^(l+8))).mp
          (by omega : 1≤m/10^(l+8))
        have z := Nat.pow_le_pow_right (by decide : 0<(10:ℕ)) (by omega : 8 ≤ l+8)
        rw [Nat.le_div_iff_mul_le hq]
        omega
      have h := (Grid.table (q%100) (mem_range.mpr (by omega))).2.2
        (m/q%100) (mem_range.mpr (by omega))
      rw [Nat.mod_mul_mod,Nat.mul_mod_mod,eq] at h
      rw [chunk_spec 2 (m/q) low,show q%1000%100=q%100 by omega]
      exact (Nat.mul_le_mul lead h).trans_eq (by unfold weights; ring)
    next => exact Nat.zero_le _
  next => exact Nat.zero_le _

theorem small_head {m p l n t : ℕ} (hp : p=m/10^(l+8)) (pos : 0<p) (hs : p<16000000)
    (hn : n<200) (h : read (failures (gather p n) t) (m%100) = 0) :
    (∑ q ∈ Ico 1 ((n+1)*1000), via m q) < t*9^l := by
  obtain ⟨g,hg,b,z⟩ := gather_ok hs hn
  rw [hg] at h
  have ht := cleared (by omega : m%100<100)
    (fun i hi => (b i hi).trans (Nat.mul_le_mul_right _ (by omega : n+1 ≤ 200))) h
  refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right ht (by positivity : 0<9^l))
  have x := z _ _ (paid hp pos)
  rw [cost,sum_mul]
  simp only [mul_assoc]
  refine le_trans ?_ x
  apply sum_le_sum
  intro i hi
  have := (mem_Ico.mp hi).2
  rw [if_pos (by omega : i<200000)]

#print axioms small_head
end RecordPacking.Matrix