import Records

/-! Finite interval maxima used in the independent A397260 verifier. -/
namespace RecordPacking
open Finset OMA.S_oeis_a397260

/-- Within a single decimal tens block the product is monotone.
Here the product of an empty prefix is one. -/
theorem same_tens {a b : ℕ} (hab : a ≤ b) (hs : a/10 = b/10) :
    digProd a ≤ digProd b := by
  by_cases z : a / 10 = 0
  · have hb : b < 10 := by omega
    by_cases h : b = 0
    · have := Nat.eq_zero_of_le_zero (hab.trans_eq h)
      simp [h,this]
    rw [single_dp b (mem_Ico.mpr ⟨by omega,hb⟩)]
    by_cases u : a = 0
    · rw [u, show digProd 0 = 1 by decide]; omega
    rw [single_dp a (mem_Ico.mpr ⟨by omega,by omega⟩)]
    exact hab
  have da := digProd_append (show 0<a/10 by omega) (Nat.mod_lt a (by decide : 0<10))
  have db := digProd_append (show 0<b/10 by omega) (Nat.mod_lt b (by decide : 0<10))
  rw [Nat.div_add_mod' a 10, hs] at da
  rw [Nat.div_add_mod' b 10] at db
  rw [da,db]
  exact Nat.mul_le_mul_right _ (by omega)

/-- The most significant differing digit, without fixing a common length. -/
theorem diff_digit {a b : ℕ} (h : a < b) :
    ∃ t : ℕ, a/10^t < b/10^t ∧ (a/10^t)/10 = (b/10^t)/10 := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases e : a/10=b/10
    · exact ⟨0,by simpa using h,by simpa using e⟩
    obtain ⟨t,u,v⟩ := ih (b/10) (by omega) (a := a/10) (by omega)
    exact ⟨t+1, by rw [pow_succ', ←Nat.div_div_eq_div_mul, ←Nat.div_div_eq_div_mul]; exact u,
      by simpa only [Nat.div_div_eq_div_mul, pow_succ'] using v⟩

/-- The endpoint and the feasible positions immediately below its decimal
cuts give an exact interval maximum. Only t with 10^t ≤ b are needed. -/
theorem interval_max {a b d M : ℕ} (_ha : 0 < a) (hlo : a ≤ d) (hhi : d ≤ b)
    (endpt : digProd b ≤ M)
    (cuts : ∀ t : ℕ, 0 < t → 10^t ≤ b → a < b/10^t*10^t →
      digProd (b/10^t*10^t-1) ≤ M) : digProd d ≤ M := by
  rcases lt_or_eq_of_le hhi with h|rfl
  · obtain ⟨t,u,v⟩ := diff_digit h
    by_cases ht : t = 0
    · subst t
      simp only [pow_zero,Nat.div_one] at v
      exact (same_tens hhi v).trans endpt
    have w : d < b/10^t*10^t := (Nat.div_lt_iff_lt_mul (by positivity)).mp u
    have hp : 1 ≤ b/10^t := (Nat.zero_le _).trans_lt u
    have htb : 10^t ≤ b := by
      rw [← one_mul (10^t)]
      exact (Nat.le_div_iff_mul_le (by positivity : 0 < 10^t)).mp hp
    have bd := same_tens (show d/10^t ≤ b/10^t-1 by omega) (by omega)
    have z := cuts t (by omega) htb (hlo.trans_lt w)
    rw [nines _ _ hp] at z
    exact (digProd_suffix_bound d t).trans ((Nat.mul_le_mul_right _ bd).trans z)
  · exact endpt

end RecordPacking
