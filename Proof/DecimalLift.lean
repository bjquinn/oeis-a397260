import DecimalCorrect
namespace RecordPacking.Inner
open Finset OMA.S_oeis_a397260
open RecordPacking.Short

/-- When all considered cofactors leave the first and last blocks disjoint,
a single bound certifies every possible length of the intervening block. -/
theorem lift_prefix {m p L r c j t T h : ℕ} (b : ℕ → ℕ) (hc : c ∈ Ico 2 17)
    (pos : 0 < m) (hp : p=m/10^(L+h)) (hr : r=m%1000)
    (bound : m < c*10^(t+h+j+3))
    (wide : ∀ q ∈ Ico 1 (B c*10^(j+3)), Wide p L b q)
    (size : ∀ i < 1000, bins (Ico 1 (B c*10^(j+3))) (upper p L b) i ≤ 2^62)
    (ok : 4*9^5 * charge (Ico 1 (B c*10^(j+3))) (upper p L b) (weights r) +
      (4*Short.top c+5*Short.full c)*5^j*9^t < 4*9^5*T) :
    A m < T*9^h := by
  have c0 := (mem_Ico.mp hc).1
  have c1 := (mem_Ico.mp hc).2
  let Q := B c*10^(j+3)
  have hs : (∑ q ∈ Ico 1 Q, via m q) ≤
      charge (Ico 1 Q) (upper p L b) (weights r) * 9^h := by
    rw [charge_eq size (bounded r),sum_mul]
    apply sum_le_sum
    intro q hq
    obtain ⟨g,u⟩ := wide q hq
    have v := separated (b:=b q) hp hr (mem_Ico.mp hq).1 (by omega) u (fits r)
    rw [show L+h-b q-3=L-b q-3+h by omega,pow_add] at v
    exact v.trans_eq (by unfold upper; ring)
  have sc := cofactor_sum (Q:=Q) pos
  have hb : c ≤ 10*B c := by unfold B; split <;> omega
  obtain ⟨all,front,_⟩ := fifteen_rows c hc
  have tr := four_tail pos (by omega : 0<c) bound hb all front
    (m.divisors.filter (fun d => d*Q ≤ m))
    (fun d x => (Nat.mem_divisors.mp (mem_filter.mp x).1).1)
    (fun d x => (mem_filter.mp x).2)
  have cmp := Nat.mul_lt_mul_of_pos_right ok (by positivity : 0 < 9^h)
  rw [pow_add 9 t h] at tr
  unfold Q at sc hs tr
  linarith only [sc,hs,tr,cmp]

#print axioms lift_prefix
end RecordPacking.Inner
