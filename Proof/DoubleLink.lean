import DoubleGrid
namespace RecordPacking.DoubleGrid
open RecordPacking.Grid (vec tailweight)
open Finset Strips Short OMA.S_oeis_a397260 Inner Short.Fixed.Frontier

theorem len_cases {q : ℕ} (h : q ∈ Ico 1 2000) :
    len 6 q = if q<10 then 1 else if q<100 then 2 else 3 := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp h
  unfold len
  by_cases s : q<10
  · rw [if_pos s,Nat.log_eq_zero_iff.mpr (Or.inl s)]
    decide
  rw [if_neg s]
  by_cases s' : q<100
  · rw [if_pos s',Nat.log_eq_of_pow_le_of_lt_pow (by omega : 10^1 ≤ q) (by omega)]
    decide
  have k := Nat.le_log_of_pow_le (by decide : 1 < 10) (by omega : 10^2 ≤ q)
  rw [if_neg s']
  omega

theorem enough {p q : ℕ} (hp : 2 ≤ p) (hq : q ∈ Ico 1 2000) :
    Wide p 6 (len 6) q ∧ upper p 6 (len 6) q ≤ high p q := by
  have lo := (mem_Ico.mp hq).1
  have hi := (mem_Ico.mp hq).2
  have a : q ≤ 2*10^(len 6 q) ∧ 10^(len 6 q) ≤ 10*q ∧ len 6 q ≤ 3 := by
    rw [len_cases hq]
    split
    · omega
    split <;> omega
  refine ⟨⟨by omega,a.1.trans (Nat.mul_le_mul_right _ hp)⟩,?_⟩
  have b : lead p (len 6 q) q ≤ Short.endpoint p q (10^(len 6 q)) := by
    unfold lead
    apply Finset.sup_le
    intro x hx
    exact endpoint_bound lo a.2.1 (mem_Icc.mp hx).1 (mem_Icc.mp hx).2
  refine (Nat.mul_le_mul_right (9^(6-len 6 q-3)) b).trans_eq ?_
  rw [len_cases hq,high,if_neg (by omega : ¬q ≥ 2000)]
  by_cases h : q<10
  · simp only [if_pos h]; rfl
  simp only [if_neg h]
  by_cases u : q<100
  · simp only [if_pos u]; rfl
  simp only [if_neg u]; rfl

theorem priced {p r : ℕ} (hp : 2 ≤ p)
    (sz : ∀ i < 1000, bins (Ico 1 2000) (upper p 6 (len 6)) i ≤ 2^62) :
    charge (Ico 1 2000) (upper p 6 (len 6)) (weights r) ≤ worth vec p (r%100) * 9 := by
  rw [charge_eq sz (bounded r),worth,sum_mul]
  have h : (∑ q ∈ Ico 1 2000, upper p 6 (len 6) q * weights r (q%1000)) ≤
      ∑ q ∈ Ico 1 2000, high p q * coeff (vec (q%100)) (r%100) * 9 := by
    apply sum_le_sum
    intro q hq
    exact (Nat.mul_le_mul (enough hp hq).2 (tailweight q r)).trans_eq (by ring)
  exact h.trans (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (le_refl _) (by decide))
    (fun _ _ _ => Nat.zero_le _))

theorem buy_low {c P r p t T : ℕ} (hc : c ∈ Ico 11 17)
    (hp : 2 ≤ p) (small : p < 1000) (hP : P/10^5=p)
    (cost : 100*t + cap100 c * 125 * 9^3 ≤ 100*T*9^4)
    (h2 : worth vec p (r%100) < t) : Cheap P r c T := by
  have b := (mem_Ico.mp hc).1
  have k := (mem_Ico.mp hc).2
  have bb : B c = 2 := by rw [B,if_neg (by omega)]
  have lim : (p+1)*10^6 ≤ 10^16 := by omega
  have wide : ∀ q ∈ Ico 1 2000, Wide p 6 (len 6) q := fun _ hq => (enough hp hq).1
  have size := bins_le (p:=p) (L:=6) (Q:=2000) (len 6) lim (by decide)
  rw [filter_eq_self.mpr wide] at size
  have h1 := priced (r:=r) hp size
  have h3 := (fifteen_rows c (mem_Ico.mpr ⟨by omega,by omega⟩)).2.2
  refine ⟨1,by decide,6,by decide,0,by decide,4,by decide,by decide,by decide,?_⟩
  change P/10^(6-1)=p at hP
  rw [hP,bb]
  refine ⟨lim,by decide,wide,?_⟩
  change 4*9^5*charge (Ico 1 2000) (upper p 6 (len 6)) (weights r) +
    (4*Short.top c+5*Short.full c)*1*9^4 < 4*9^5*(T*9^5)
  linarith only [cost,h1,h2,h3]



#print axioms buy_low
end RecordPacking.DoubleGrid
