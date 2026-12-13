import DecimalScreen

namespace RecordPacking.Inner
open Finset OMA.S_oeis_a397260
open RecordPacking.Short

def loose (s r i : ℕ) := 9^(3-s) * shortWeight s r (i%10^s)

theorem bins_sum (S : Finset ℕ) (u v : ℕ → ℕ) :
    (∑ q ∈ S, u q * v (q%1000)) = ∑ i ∈ range 1000, bins S u i * v i := by
  have maps : ∀ q ∈ S, q%1000 ∈ range 1000 :=
    fun q _ => mem_range.mpr (Nat.mod_lt q (by decide))
  rw [← sum_fiberwise_of_maps_to maps (fun q => u q * v (q%1000))]
  apply sum_congr rfl
  intro i _
  rw [bins,sum_mul]
  apply sum_congr rfl
  intro q hq
  exact congrArg (fun a => u q * v a) (mem_filter.mp hq).2

theorem expand_screen (S : Finset ℕ) (u : ℕ → ℕ) {s : ℕ} (r : ℕ) (hs : s ≤ 3) :
    screen S u s r = ∑ i ∈ range 1000, bins S u i * loose s r i := by
  rw [← bins_sum]
  have maps : ∀ q ∈ S, q%10^s ∈ range (10^s) :=
    fun q _ => mem_range.mpr (Nat.mod_lt q (by positivity))
  rw [← sum_fiberwise_of_maps_to maps (fun q => u q * loose s r (q%1000))]
  apply sum_congr rfl
  intro a _
  rw [sum_mul]
  apply sum_congr rfl
  intro q hq
  have hd : 10^s ∣ (1000:ℕ) := pow_dvd_pow 10 hs
  rw [mul_assoc,loose,Nat.mod_mod_of_dvd _ hd,(mem_filter.mp hq).2]

def discount (S : Finset ℕ) (u : ℕ → ℕ) (s r i : ℕ) :=
  bins S u i * (loose s r i - weights r i)

/-- Correct any subset of the coarse bins, in any order. If the corrected
upper bound is sufficient, the rest of the bins may stay coarse. -/
theorem corrected {S : Finset ℕ} {u : ℕ → ℕ} {s r : ℕ} (hs : s ≤ 3)
    (size : ∀ i < 1000, bins S u i ≤ 2^62)
    {A : Finset ℕ} (sub : A ⊆ range 1000) :
    charge S u (weights r) + ∑ i ∈ A, discount S u s r i ≤ screen S u s r := by
  refine le_trans (Nat.add_le_add_left (sum_le_sum_of_subset sub) _) ?_
  rw [charge_eq size (bounded r),bins_sum,← sum_add_distrib,expand_screen S u r hs]
  apply sum_le_sum
  intro i hi
  have fit := trunc_bound (q:=i) (r:=r) hs
  rw [Nat.mod_eq_of_lt (mem_range.mp hi)] at fit
  change weights r i ≤ loose s r i at fit
  rw [discount,← Nat.mul_add,Nat.add_sub_of_le fit]

#print axioms corrected
end RecordPacking.Inner
