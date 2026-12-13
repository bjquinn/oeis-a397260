import Summation

namespace RecordPacking.Paired
open Finset OMA.S_oeis_a397260

theorem no_six (t : ℕ) : via (10^(t+1)-2) 6 = 0 := by
  have rem : 10^(t+1)%3=1 := by
    rw [Nat.pow_mod]
    norm_num
  have b := Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ t+1 by omega)
  rw [via,if_neg (by omega)]

/-- A number beginning with 97 and ending with 998 cannot make
both its own contribution and the one from cofactor 14 large. -/
theorem fourteen {m t : ℕ} (hlo : 97*10^(t+3) ≤ m) (hhi : m < 98*10^(t+3))
    (hr : m%1000=998) :
    digProd m + via m 14 ≤ 56*9^(t+3) := by
  have base : 0 < 10^t := by positivity
  rw [pow_add 10 t 3] at hlo hhi
  have pin : m/10/10^(t+2) = 97 := by
    rw [Nat.div_div_eq_div_mul,pow_add 10 t 2]
    apply Nat.div_eq_of_lt_le
    · omega
    · omega
  have unit : digProd m = 8*digProd (m/10) := by
    have d := digProd_append (show 0 < m/10 by omega) (show 8<10 by decide)
    rw [show m/10*10+8=m by omega] at d
    exact d
  rw [unit,via,pow_succ 9 (t+2)]
  split
  next hd =>
    have strict : m/10+1 < 98*10^(t+2) := by
      rw [pow_add 10 t 2]
      omega
    have a := missing_nine (t+2) (by decide : 0<97) pin strict
    rw [show digProd 97=63 by decide, pow_add 9 t 2] at a
    let d := m/14
    have hd' : m=14*d := (Nat.mul_div_cancel' hd).symm
    have rem : d%1000=357 ∨ d%1000=857 := by omega
    have ch : chunk 3 d ≤ 280 := by
      rw [← chunk_mod]
      rcases rem with h|h <;> rw [show d % 10^3 = _ from h] <;> decide
    have lead : d/10^3/10^t = 6 := by
      rw [Nat.div_div_eq_div_mul]
      apply Nat.div_eq_of_lt_le
      · omega
      · omega
    have u := digProd_suffix_bound (d/10^3) t
    rw [lead, show digProd 6=6 by decide] at u
    have g := Nat.mul_le_mul u ch
    rw [← chunk_mod 3 d,← chunk_spec 3 d (by omega)] at g
    change 8*digProd (m/10)+digProd d ≤ _
    rw [pow_add 9 t 2]
    omega
  next =>
    have a := digProd_suffix_bound (m/10) (t+2)
    rw [pin,show digProd 97=63 by decide] at a
    omega

#print axioms no_six
#print axioms fourteen
end RecordPacking.Paired
