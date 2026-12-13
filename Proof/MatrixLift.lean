import MatrixCheck
import MatrixPay
namespace RecordPacking.Matrix
open Finset OMA.S_oeis_a397260 Short
set_option maxHeartbeats 1800000

theorem lift {c T a l j m p : ℕ} (hc : c ∈ Ico 2 17)
    (hm : 0<m) (hu : m<c*10^(a+8+l)) (hp : p=m/10^(l+8))
    (pos : 0<p) (hs : p<16000000) (hj : j≤2)
    (h : read (failures (gather p (B c*10^j-1)) (enough c T a j)) (m%100) = 0) :
    A m < T*9^(a+6+l) := by
  have bj : 1 ≤ B c*10^j ∧ B c*10^j ≤ 200 := by
    have z : j=0 ∨ j=1 ∨ j=2 := by omega
    unfold B
    rcases z with rfl|rfl|rfl <;> split <;> decide
  have u := small_head hp pos hs (by omega : B c*10^j-1<200) h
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

theorem test_true {c T a l m p : ℕ} (hc : c ∈ Ico 2 17)
    (hm : 0<m) (hu : m<c*10^(a+8+l)) (hp : p=m/10^(l+8))
    (pos : 0<p) (hs : p<16000000) (ok : test c T p a) :
    A m < T*9^(a+6+l) := by
  rcases ok with x|x
  · apply lift hc hm hu hp pos hs (by decide : 0≤2)
    unfold attempt at x
    rw [x,read,Nat.shiftRight_eq_div_pow,Nat.zero_div,Nat.zero_mod]
  · apply lift hc hm hu hp pos hs (by decide : 1≤2)
    unfold attempt at x
    rw [x,read,Nat.shiftRight_eq_div_pow,Nat.zero_div,Nat.zero_mod]

#print axioms lift
#print axioms test_true
end RecordPacking.Matrix