import Joint

/-! Summing a cofactor estimate and recombining the five comparisons. -/
namespace RecordPacking
open Finset OMA.S_oeis_a397260

/-- Contribution expressed as a function of the cofactor. -/
def via (m q : ℕ) := if q ∣ m then digProd (m/q) else 0

theorem cofactor_sum {m Q : ℕ} (hm : 0 < m) :
    A m ≤ (∑ q ∈ Ico 1 Q, via m q) +
      ∑ d ∈ m.divisors.filter (fun d => d*Q ≤ m), digProd d := by
  let s := m.divisors.filter (fun d => m < d*Q)
  have hd (d : ℕ) (h : d ∈ s) : d ∣ m :=
    (Nat.mem_divisors.mp (mem_filter.mp h).1).1
  have hp (d : ℕ) (h : d ∈ s) := Nat.pos_of_dvd_of_pos (hd d h) hm
  have back (d : ℕ) (h : d ∈ s) : m/(m/d)=d := by
    have pos := Nat.div_pos (Nat.le_of_dvd hm (hd d h)) (hp d h)
    exact Nat.div_eq_of_eq_mul_left pos (Nat.mul_div_cancel' (hd d h)).symm
  have inj : Set.InjOn (fun d => m/d) ↑s := by
    intro d h e k b
    exact (back d h).symm.trans ((congrArg (fun t => m/t) b).trans (back e k))
  have sub : s.image (fun d => m/d) ⊆ Ico 1 Q := by
    intro q h
    obtain ⟨d,hd',rfl⟩ := mem_image.mp h
    exact mem_Ico.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm (hd d hd')) (hp d hd'),
      (Nat.div_lt_iff_lt_mul (hp d hd')).mpr
        (by rw [mul_comm]; exact (mem_filter.mp hd').2)⟩
  unfold A
  rw [← sum_filter_add_sum_filter_not m.divisors (fun d => m < d*Q) digProd]
  simp only [not_lt]
  apply Nat.add_le_add_right
  calc
    _ = ∑ q ∈ s.image (fun d => m/d), via m q := by
      rw [sum_image inj]
      apply sum_congr rfl
      intro d h
      rw [via, if_pos (show m/d ∣ m from ⟨d,(Nat.div_mul_cancel (hd d h)).symm⟩), back d h]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

/-- A head allowance for cofactors 1 and 2 together and separate
allowances for higher cofactors can be combined at any positive scale. -/
theorem head_sum {m Q D z : ℕ} (hQ : 3 ≤ Q) (v : ℕ → ℕ)
    (h12 : D*(via m 1+via m 2) ≤ z)
    (hv : ∀ q ∈ Ico 3 Q, D*via m q ≤ v q) :
    D*(∑ q ∈ Ico 1 Q, via m q) ≤ z + ∑ q ∈ Ico 3 Q, v q := by
  have b : Ico (1:ℕ) 3 = {1,2} := by decide
  rw [← sum_Ico_consecutive (via m) (show 1 ≤ 3 by decide) hQ, b,
      sum_insert (by decide),sum_singleton,mul_add, mul_sum]
  exact Nat.add_le_add h12 (sum_le_sum hv)

/-- Integer comparison, using D in the head and 4*9^5 in the tail.
For any target, provide an integer lower bound T. -/
theorem verify_piece {m c B R U l j D z T : ℕ} (hm : 0 < m) (hc : 0 < c)
    (hk : m < c*10^(l+j+3)) (hb : c ≤ 10*B) (hQ : 3 ≤ B*10^(j+3))
    (full : FourRow c R (Ico 10 100))
    (first : FourRow c U ((Ico 10 100).filter (fun a => a*B < 10*c)))
    (v : ℕ → ℕ) (h12 : D*(via m 1+via m 2) ≤ z)
    (hv : ∀ q ∈ Ico 3 (B*10^(j+3)), D*via m q ≤ v q)
    (margin : 4*9^5*(z + ∑ q ∈ Ico 3 (B*10^(j+3)), v q) +
      D*((4*U+5*R)*5^j*9^l) < 4*9^5*D*T) :
    A m < T := by
  let Q := B*10^(j+3)
  let s := m.divisors.filter (fun d => d*Q ≤ m)
  have a := cofactor_sum (Q := Q) hm
  have b := head_sum hQ v h12 hv
  have u := four_tail hm hc hk hb full first s
    (fun d h => (Nat.mem_divisors.mp (mem_filter.mp h).1).1)
    (fun d h => (mem_filter.mp h).2)
  apply Nat.lt_of_mul_lt_mul_left (a := 4*9^5*D)
  apply lt_of_le_of_lt _ margin
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ a
    _ = 4*9^5*(D*(∑ q ∈ Ico 1 Q, via m q)) + D*(4*9^5*(∑ d ∈ s, digProd d)) := by
      unfold s; ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ b) (Nat.mul_le_mul_left _ u)
end RecordPacking
