import SevenLaw

namespace RecordPacking.Quarter.Last
open Finset Strips OMA.S_oeis_a397260

theorem excess_split  {m Q : ℕ} (hm : 0 < m) (t : ℕ) :
    (∑ d ∈ m.divisors, (digProd d - t)) ≤ (∑ q ∈ Ico 1 Q, (via m q - t)) +
      ∑ d ∈ m.divisors.filter (fun d => d*Q ≤ m), (digProd d - t) := by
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
  rw [← sum_filter_add_sum_filter_not m.divisors (fun d => m < d*Q) (fun d => digProd d - t)]
  simp only [not_lt]
  apply Nat.add_le_add_right
  calc
    _ = ∑ q ∈ s.image (fun d => m/d), (via m q - t) := by
      rw [sum_image inj]
      apply sum_congr rfl
      intro d h
      rw [via, if_pos (show m/d ∣ m from ⟨d,(Nat.div_mul_cancel (hd d h)).symm⟩), back d h]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)


theorem remainder_sum {m Q d t k : ℕ} (hm : 0<m) (hu : m<d*Q)
    (hd : d≤1+2^k) (h : d≤100000) :
    A m ≤ (∑ q ∈ Ico 1 Q, (via m q - t)) +
      (t*m.divisors.card + total (Next.extra d t) 1 k) := by
  let s := m.divisors.filter (fun x => x*Q≤m)
  have lim (x : ℕ) (hx : x∈s) : x<d :=
    Nat.lt_of_mul_lt_mul_right ((mem_filter.mp hx).2.trans_lt hu)
  have part (x : ℕ) (hx : x∈s) : digProd x - t ≤ Next.extra d t x := by
    have bd := lim x hx
    rw [Next.extra,if_pos bd,fast_eq (by omega : x<10^(4+1))]
  have big : s ⊆ Ico 1 (1+2^k) := by
    intro x hx
    exact mem_Ico.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hx).1).1 hm,
      (lim x hx).trans_le hd⟩
  have tail : (∑ x ∈ s, (digProd x - t)) ≤ total (Next.extra d t) 1 k := by
    rw [total_eq]
    exact (sum_le_sum part).trans (sum_le_sum_of_subset_of_nonneg big (fun _ _ _ => Nat.zero_le _))
  have u : A m ≤ ∑ x ∈ m.divisors, (t + (digProd x - t)) :=
    sum_le_sum (fun _ _ => by omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm] at u
  have e := excess_split (Q:=Q) hm t
  unfold s at tail
  omega

theorem final_cost {m : ℕ} (hm : 0<m) (hi : m<160000000) :
    A m ≤ (∑ q ∈ Ico 1 2000, (via m q - 14500)) + 18900000 := by
  have b := remainder_sum (d:=80000) (t:=14500) (k:=17) (Q:=2000) hm (by omega) (by decide) (by decide)
  have cnt := Next.cap (M:=160000000) (N:=960) hm (by omega) (by decide +kernel)
  rw [Seven.small4] at b
  apply b.trans
  apply Nat.add_le_add_left
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 14500 cnt) 4977028).trans (by decide)

#print axioms final_cost
end RecordPacking.Quarter.Last
