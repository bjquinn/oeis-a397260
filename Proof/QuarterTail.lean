import Quarter
import GridPass
namespace RecordPacking.Quarter
open Finset OMA.S_oeis_a397260 Strips

def excess (d : ℕ) := if d < 6000 then Short.fast 4 d - 900 else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem total_excess : total excess 1 13 = 214051 := by decide +kernel

theorem price {m : ℕ} (s : Finset ℕ) (h : s ⊆ m.divisors) (lo : ∀ d ∈ s, 0<d)
    (hi : ∀ d ∈ s, d<6000) :
    (∑ d ∈ s, digProd d) ≤ 900*m.divisors.card + 214051 := by
  have part (d : ℕ) (hd : d ∈ s) : digProd d ≤ 900 + excess d := by
    have bd := hi d hd
    rw [excess,if_pos bd,fast_eq (by omega : d<10^(4+1))]
    omega
  have big : s ⊆ Ico 1 (1+2^13) := by
    intro d hd
    exact mem_Ico.mpr ⟨lo d hd,(hi d hd).trans (by decide)⟩
  have u := sum_le_sum part
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm] at u
  rw [← total_excess,total_eq]
  exact u.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (card_le_card h))
    (sum_le_sum_of_subset_of_nonneg big (fun _ _ _ => Nat.zero_le _)))

def reserve (r : ℕ) := if r%5=0 then 610000 else 510000

theorem small_divisors {m : ℕ} (hm : 0<m) (hu : m<6000000) :
    (∑ d ∈ m.divisors.filter (fun d => d*1000 ≤ m), digProd d) ≤ reserve (m%100) := by
  have b := price (m.divisors.filter (fun d => d*1000 ≤ m)) (filter_subset _ _)
    (fun _ hd => Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hd).1).1 hm)
    (fun _ hd => by have := (mem_filter.mp hd).2; omega)
  apply b.trans
  unfold reserve
  split
  · have t : m.divisors.card < 421 := tau_bound (b:=0) hm hu.le (by decide) (by simp)
    omega
  next hh =>
    have u : ¬5 ∣ m := by omega
    have t : m.divisors.card < 321 := tau_bound (b:=1) hm hu.le (by decide) (fun _ => u)
    omega

#print axioms total_excess
#print axioms small_divisors
end RecordPacking.Quarter
