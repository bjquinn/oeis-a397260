import GridChecks
import GridPass
namespace RecordPacking.Grid
open Finset Short OMA.S_oeis_a397260

/-- A whole prefix at every normalized scale K = l+6. -/
theorem initial {p m l : ℕ} (ok : (30 ≤ p ∧ p ≤ 33) ∨ p=40)
    (lo : p*10^(l+5) ≤ m) (hi : m < (p+1)*10^(l+5)) :
    A m < 582 * 9^(l+4) := by
  have hp : 0 < p := by omega
  have hm := lt_of_lt_of_le (by positivity : 0 < p*10^(l+5)) lo
  have cap (c : ℕ) (hc : p+1 ≤ c*10) : m < c*10^(1+l+5) := by
    rw [show 1+l+5=1+(l+5) by omega,pow_add 10 1,pow_one,← mul_assoc]
    exact hi.trans_le (Nat.mul_le_mul_right _ hc)
  rw [show l+4=1+l+3 by omega]
  rcases ok with h|rfl
  · have test : check vec p 2477142 = true := by
      rcases (show p=30 ∨ p=31 ∨ p=32 ∨ p=33 by omega) with rfl|rfl|rfl|rfl
      · exact pass30
      · exact pass31
      · exact pass32
      · exact pass33
    exact grid_pass (by decide) hm (cap 4 (by omega)) hp lo hi (by decide) test
  exact grid_pass (by decide) hm (cap 5 (by decide)) hp lo hi (by decide) pass40

theorem continuous {m l : ℕ} (lo : 30*10^(l+5) ≤ m) (hi : m < 34*10^(l+5)) :
    A m < 582 * 9^(l+4) := by
  have hp := (Nat.le_div_iff_mul_le (by positivity : 0 < 10^(l+5))).mpr lo
  have hu := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10^(l+5))).mpr hi
  exact initial (p:=m/10^(l+5)) (by omega) (Nat.div_mul_le_self _ _)
    ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 10^(l+5))).mp (Nat.lt_succ_self _))

#print axioms initial
#print axioms continuous
end RecordPacking.Grid
