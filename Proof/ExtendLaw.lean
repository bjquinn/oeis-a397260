import ExtendGrid
namespace RecordPacking.Extend
open Finset Strips Short OMA.S_oeis_a397260 Inner Short.Fixed.Frontier
open Grid (vec tailweight)
open Uniform (lastBound lastBound_ok)

theorem len_cases {q : ℕ} (h : q ∈ Ico 1 10000) :
    len 7 q = if q<10 then 1 else if q<100 then 2 else if q<1000 then 3 else 4 := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp h
  unfold len
  by_cases s : q<10
  · rw [if_pos s,Nat.log_eq_zero_iff.mpr (Or.inl s)]
    decide
  rw [if_neg s]
  by_cases s' : q<100
  · rw [if_pos s',Nat.log_eq_of_pow_le_of_lt_pow (by omega : 10^1 ≤ q) (by omega)]
    decide
  rw [if_neg s']
  by_cases u : q<1000
  · rw [if_pos u,Nat.log_eq_of_pow_le_of_lt_pow (by omega : 10^2 ≤ q) (by omega)]
    decide
  rw [if_neg u,Nat.log_eq_of_pow_le_of_lt_pow (by omega : 10^3 ≤ q) (by omega)]
  decide

theorem enough {p q : ℕ} (hp : 0 < p) (hq : q ∈ Ico 1 10000) :
    Wide p 7 (len 7) q ∧ upper p 7 (len 7) q ≤ cost p q := by
  have lo := (mem_Ico.mp hq).1
  have hi := (mem_Ico.mp hq).2
  have a : q ≤ 10^(len 7 q) ∧ 10^(len 7 q) ≤ 10*q ∧ len 7 q ≤ 4 := by
    rw [len_cases hq]
    split
    · omega
    split
    · omega
    split <;> omega
  refine ⟨⟨by omega,a.1.trans (Nat.le_mul_of_pos_left _ hp)⟩,?_⟩
  have b : lead p (len 7 q) q ≤ lastBound p q (10^(len 7 q)) := by
    unfold lead
    apply Finset.sup_le
    intro x hx
    exact lastBound_ok lo a.2.1 (mem_Icc.mp hx).1 (mem_Icc.mp hx).2
  refine (Nat.mul_le_mul_right (9^(7-len 7 q-3)) b).trans_eq ?_
  rw [len_cases hq,cost,if_neg (by omega : ¬q ≥ 10000)]
  by_cases h : q<10
  · simp only [if_pos h]; rfl
  simp only [if_neg h]
  by_cases u : q<100
  · simp only [if_pos u]; rfl
  simp only [if_neg u]
  by_cases v : q<1000
  · simp only [if_pos v]; rfl
  simp only [if_neg v]; rfl


theorem priced {p r : ℕ} (hp : 0 < p)
    (sz : ∀ i < 1000, bins (Ico 1 10000) (upper p 7 (len 7)) i ≤ 2^62) :
    charge (Ico 1 10000) (upper p 7 (len 7)) (weights r) ≤ extra p (r%100) * 9 := by
  rw [charge_eq sz (bounded r),extra,total_eq,sum_mul]
  have h : (∑ q ∈ Ico 1 10000, upper p 7 (len 7) q * weights r (q%1000)) ≤
      ∑ q ∈ Ico 1 10000, line p (r%100) q * 9 := by
    apply sum_le_sum
    intro q hq
    have u := Nat.mul_le_mul (enough hp hq).2 (tailweight q r)
    have e : line p (r%100) q = cost p q * coeff (vec (q%100)) (r%100) := by
      unfold line
      dsimp only
      split
      next eq => rw [eq,mul_zero]
      next => rfl
    rw [e]
    exact u.trans_eq (by ring)
  exact h.trans (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (le_refl _) (by decide))
    (fun _ _ _ => Nat.zero_le _))

theorem deep {a P r p : ℕ} (hp : 0 < p) (small : p < 10000000)
    (hP : P/10^(6-a)=p) (ha : 2 ≤ a) (ha' : a ≤ 6)
    (h2 : extra p (r%100) < 233724143 * 9^(a-2)) : Cheap P r 5 582 := by
  have lim : (p+1)*10^7 ≤ 10^16 := by omega
  have wide : ∀ q ∈ Ico 1 10000, Wide p 7 (len 7) q := fun _ hq => (enough hp hq).1
  have size := bins_le (p:=p) (L:=7) (Q:=10000) (len 7) lim (by decide)
  rw [filter_eq_self.mpr wide] at size
  have h1 := priced (r:=r) hp size
  have h3 := (fifteen_rows 5 (by decide)).2.2
  refine ⟨a,ha',7,by omega,1,by decide,a+3,by omega,by omega,by omega,?_⟩
  rw [hP,show B 5=1 by decide]
  refine ⟨lim,by decide,wide,?_⟩
  change 4*9^5*charge (Ico 1 10000) (upper p 7 (len 7)) (weights r) +
    (4*Short.top 5+5*Short.full 5)*5*9^(a+3) < 4*9^5*(582*9^(7+a-2))
  rw [show a+3=5+(a-2) by omega,show 7+a-2=7+(a-2) by omega,pow_add 9 5,pow_add 9 7]
  norm_num [cap100] at h3
  have u := Nat.mul_le_mul_right (9^(a-2)) h3
  have v : 0 < (9:ℕ)^(a-2) := by positivity
  linarith only [h1,h2,u,v]

#print axioms deep
end RecordPacking.Extend
