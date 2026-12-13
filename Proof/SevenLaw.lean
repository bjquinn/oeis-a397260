import SevenTail
import NextLaw

namespace RecordPacking.Quarter.Seven
open Grid (vec)
open Finset Strips Short DoubleGrid OMA.S_oeis_a397260

theorem direct_bound (m q : ℕ) : via m q ≤ raw m q := by
  unfold via raw
  by_cases h : q ∣ m
  · rw [if_pos h,if_pos (Nat.mod_eq_zero_of_dvd h)]
    exact fast_bound _ _
  · rw [if_neg h]
    exact Nat.zero_le _

theorem rescue {m : ℕ} (hm : 0 < m) (hu : m < 160000000)
    (check : total (raw m) 1 14 + 2150000 < threshold m) :
    A m < threshold m := by
  have b := Next.mass_cap (d:=10000) (t:=1400) (k:=14) (Q:=16385) hm (by omega) (by decide) (by decide)
  rw [small5] at b
  have cnt := Next.cap (M:=160000000) (N:=960) hm (by omega) (by decide +kernel)
  have tail : (∑ d ∈ m.divisors.filter (fun d => d*16385 ≤ m), digProd d) ≤ 2150000 := by omega
  have u : (∑ q ∈ Ico 1 16385, via m q) ≤ total (raw m) 1 14 := by
    rw [total_eq]
    exact sum_le_sum (fun q _ => direct_bound _ q)
  exact ((cofactor_sum (Q:=16385) hm).trans (Nat.add_le_add u tail)).trans_lt check

theorem rise {x y : ℕ} (h : x≤y) : threshold x ≤ threshold y := by
  unfold threshold
  split_ifs <;> omega

#print axioms rescue
end RecordPacking.Quarter.Seven
