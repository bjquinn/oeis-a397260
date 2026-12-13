import MatrixRow
namespace RecordPacking.Matrix
open Finset OMA.S_oeis_a397260 Short
set_option maxHeartbeats 2000000

theorem paid3 {w : ℕ → ℕ} {m p l : ℕ} (hp : p=m/10^(l+9)) (pos : 0<p) (hw : Simd.Safe (m%1000) w) :
    Billed p (fun q => if q<200000 then via m q else 0)
      (fun i => w i * 9^l) := by
  intro q hq _ v hv
  have u : p = m/10^(l+3)/1000000 := by
    rw [Nat.div_div_eq_div_mul,show (1000000:ℕ)=10^6 by decide,← pow_add]
    exact hp
  have a := hv.2 (m/10^(l+3)) (by omega) (by omega)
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
        have r := (Nat.le_div_iff_mul_le (by positivity : 0<10^(l+9))).mp
          (by omega : 1≤m/10^(l+9))
        have z := Nat.pow_le_pow_right (by decide : 0<(10:ℕ)) (by omega : 9 ≤ l+9)
        rw [Nat.le_div_iff_mul_le hq]
        omega
      have h := hw q (m/q%1000) (by omega) (by rw [Nat.mul_mod_mod,eq])
      rw [chunk_spec 3 (m/q) low]
      exact (Nat.mul_le_mul lead h).trans_eq (by ring)
    next => exact Nat.zero_le _
  next => exact Nat.zero_le _

theorem small_three {w : ℕ → ℕ} {m p l n t : ℕ} (hp : p=m/10^(l+9)) (pos : 0<p) (hs : p<16000000)
    (hn : n<200) (hw : Simd.Safe (m%1000) w) (bd : ∀ i<1000, w i ≤ 1024)
    (h : Simd.dot (gather p n) (Simd.backwards w 1000)<t) :
    (∑ q ∈ Ico 1 ((n+1)*1000), via m q) < t*9^l := by
  obtain ⟨g,hg,b,z⟩ := gather_ok hs hn
  rw [hg,Simd.dot_eq g w (fun i hi => (b i hi).trans (Nat.mul_le_mul_right _ (by omega))) bd] at h
  refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right h (by positivity : 0<9^l))
  have x := z _ _ (paid3 hp pos hw)
  rw [sum_mul]
  simp only [mul_assoc]
  refine le_trans ?_ x
  apply sum_le_sum
  intro i hi
  have := (mem_Ico.mp hi).2
  rw [if_pos (by omega : i<200000)]


theorem lift3 {w : ℕ → ℕ} {c T a l j m p : ℕ} (hc : c ∈ Ico 2 17)
    (hm : 0<m) (hu : m<c*10^(a+8+l)) (hp : p=m/10^(l+9))
    (pos : 0<p) (hs : p<16000000) (hj : j≤2)
    (hw : Simd.Safe (m%1000) w) (bd : ∀ i<1000, w i ≤ 1024)
    (h : Simd.dot (gather p (B c*10^j-1)) (Simd.backwards w 1000)<enough c T a j) :
    A m < T*9^(a+6+l) := by
  have bj : 1 ≤ B c*10^j ∧ B c*10^j ≤ 200 := by
    have z : j=0 ∨ j=1 ∨ j=2 := by omega
    unfold B
    rcases z with rfl|rfl|rfl <;> split <;> decide
  have u := small_three hp pos hs (by omega : B c*10^j-1<200) hw bd h
  rw [Nat.sub_add_cancel bj.1,mul_assoc,show 10^j*1000=10^(j+3) by rw [pow_add]; rfl] at u
  have ht : 0 < enough c T a j := Nat.pos_of_mul_pos_right (Nat.zero_le _ |>.trans_lt u)
  have cmp : 100*enough c T a j + cap100 c * 5^(j+3) * 9^(a+5-j) ≤ 100*(T*9^(a+6)) := by
    unfold enough at ht ⊢
    omega
  have hb : c ≤ 10*B c := by
    have := (mem_Ico.mp hc).2
    unfold B; split <;> omega
  obtain ⟨all,front,rhs⟩ := fifteen_rows c hc
  let Q := B c*10^(j+3)
  have bound : m < c*10^(a+5-j+l+j+3) := by
    rw [show a+5-j+l+j+3=a+8+l by omega]
    exact hu
  have tr := four_tail hm (by have := (mem_Ico.mp hc).1; omega : 0<c) bound hb all front
    (m.divisors.filter (fun d => d*Q ≤ m))
    (fun d x => (Nat.mem_divisors.mp (mem_filter.mp x).1).1)
    (fun d x => (mem_filter.mp x).2)
  have sc := cofactor_sum (Q:=Q) hm
  have x := Nat.mul_le_mul_right (9^l) cmp
  have y := Nat.mul_le_mul_right (5^j*9^(a+5-j)*9^l) rhs
  rw [pow_add 9 (a+5-j) l] at tr
  rw [pow_add 5 j 3] at x
  rw [pow_add 9 (a+6) l]
  unfold Q at tr sc
  linarith only [tr,sc,x,y,u]

#print axioms lift3
end RecordPacking.Matrix