import ThinPay
namespace RecordPacking.Thin
open Finset OMA.S_oeis_a397260 Short Matrix Short.Fixed.Frontier
set_option maxHeartbeats 2200000

noncomputable def headCost (c p d j : ℕ) := gather (10^d) p (B c*10^j-1)
noncomputable def marks (c p d z j : ℕ) :=
  signal (headCost c p d j) (enough c (standard c) z j)

theorem head_ok {c p d j : ℕ} (hs : p<16000000) (hd : d≤6) (hj : j≤2) (z : ℕ) :
    marks c p d z j = failures (gather (10^d) p (B c*10^j-1)) (enough c (standard c) z j) := by
  have bj : B c*10^j ≤ 200 := by
    have v : j=0 ∨ j=1 ∨ j=2 := by omega
    unfold B
    rcases v with rfl|rfl|rfl <;> split <;> decide
  obtain ⟨g,x,y,_⟩ := gather_ok (10^d) (Nat.pow_le_pow_right (by decide : 0<10) hd)
    hs (by omega : B c*10^j-1<200)
  rw [marks,headCost,signal,failures,x,folded_eq
    (fun i hi => (y i hi).trans (Nat.mul_le_mul_right _ (by omega)))]

theorem balance {c T a l j m : ℕ} (hc : c ∈ Ico 2 17)
    (hm : 0<m) (hu : m<c*10^(a+8+l)) (hj : j≤2)
    (u : (∑ q ∈ Ico 1 ((B c*10^j-1+1)*1000), via m q) < enough c T a j*9^l) :
    A m < T*9^(a+6+l) := by
  have bj : 1 ≤ B c*10^j := by
    have z : j=0 ∨ j=1 ∨ j=2 := by omega
    unfold B
    rcases z with rfl|rfl|rfl <;> split <;> decide
  rw [Nat.sub_add_cancel bj,mul_assoc,show 10^j*1000=10^(j+3) by rw [pow_add]; rfl] at u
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


theorem through_two {c p d j z l m : ℕ} (hc : c ∈ Ico 2 17)
    (hm : 200000000≤m) (hu : m<c*10^(z+8+l)) (hp : p=m/10^(l+2+d))
    (hs : p<16000000) (hd : d≤6) (hj : j≤2)
    (ok : read (marks c p d z j) (m%100)=0) :
    A m < standard c*9^(z+6+l) := by
  have bj : B c*10^j ≤ 200 := by
    have v : j=0 ∨ j=1 ∨ j=2 := by omega
    unfold B
    rcases v with rfl|rfl|rfl <;> split <;> decide
  rw [head_ok hs hd hj] at ok
  exact balance hc (by omega) hu hj (small_head hp hm hs hd (by omega) ok)

theorem through_three {c p d j z l m : ℕ} (hc : c ∈ Ico 2 17)
    (hm : 200000000≤m) (hu : m<c*10^(z+8+l)) (hp : p=m/10^(l+3+d))
    (hs : p<16000000) (hd : d≤6) (hj : j≤2)
    (code : m%100 ∈ Matrix.codes)
    (ok : Simd.dot (headCost c p d j)
       (Simd.backwards (Matrix.digits (m%100) (m%1000/100)) 1000) < enough c (standard c) z j) :
    A m < standard c*9^(z+6+l) := by
  have bj : B c*10^j ≤ 200 := by
    have v : j=0 ∨ j=1 ∨ j=2 := by omega
    unfold B
    rcases v with rfl|rfl|rfl <;> split <;> decide
  obtain ⟨h,b⟩ := digit_valid code (by omega : m%1000/100<10)
  rw [show m%1000/100*100+m%100=m%1000 by omega] at h
  exact balance hc (by omega) hu hj (small_three hp hm hs hd (by omega) h b ok)

#print axioms through_two
#print axioms through_three
end RecordPacking.Thin