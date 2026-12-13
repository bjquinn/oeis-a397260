import WindowRuns
namespace RecordPacking.Window
open Finset Strips
set_option maxRecDepth 8000

theorem more {a b c d : ℕ} (h : (∑ q ∈ Ico 1 a, term q) = c)
    (h1 : total term a 13 = d) (ha : 1 ≤ a) (hb : a + 2^13 = b) :
    (∑ q ∈ Ico 1 b, term q) = c + d := by
  rw [total_eq,hb] at h1
  rw [← sum_Ico_consecutive term ha (by omega : a ≤ b),h,h1]

theorem all_cost : (∑ q ∈ Ico 1 100000, term q) ≤ 14077548508900536 := by
  have h0 : (∑ q ∈ Ico 1 8193, term q) = 14020588604000151 := by rw [← show 1+2^13=(8193:ℕ) by decide,← total_eq]; exact run0
  have h1 : (∑ q ∈ Ico 1 16385, term q) = 14042693267630856 := more h0 run1 (by decide) (by decide)
  have h2 : (∑ q ∈ Ico 1 24577, term q) = 14053316213757285 := more h1 run2 (by decide) (by decide)
  have h3 : (∑ q ∈ Ico 1 32769, term q) = 14059338131671353 := more h2 run3 (by decide) (by decide)
  have h4 : (∑ q ∈ Ico 1 40961, term q) = 14061730124917692 := more h3 run4 (by decide) (by decide)
  have h5 : (∑ q ∈ Ico 1 49153, term q) = 14065239199507623 := more h4 run5 (by decide) (by decide)
  have h6 : (∑ q ∈ Ico 1 57345, term q) = 14067276390040725 := more h5 run6 (by decide) (by decide)
  have h7 : (∑ q ∈ Ico 1 65537, term q) = 14068469575711323 := more h6 run7 (by decide) (by decide)
  have h8 : (∑ q ∈ Ico 1 73729, term q) = 14068806506345628 := more h7 run8 (by decide) (by decide)
  have h9 : (∑ q ∈ Ico 1 81921, term q) = 14071111379914473 := more h8 run9 (by decide) (by decide)
  have h10 : (∑ q ∈ Ico 1 90113, term q) = 14074377750290448 := more h9 run10 (by decide) (by decide)
  have h11 : (∑ q ∈ Ico 1 98305, term q) = 14077533779013456 := more h10 run11 (by decide) (by decide)
  have h12 : (∑ q ∈ Ico 1 106497, term q) = 14077548508900536 := more h11 run12 (by decide) (by decide)
  exact (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (le_refl _) (by decide : 100000 ≤ (106497:ℕ)))
    (fun _ _ _ => Nat.zero_le _)).trans_eq h12

theorem priced_sum : term 1 + term 2 + (∑ q ∈ Ico 3 100000, term q) ≤ 14077548508900536 := by
  have separate (f : ℕ → ℕ) (u : ℕ) (hu : 3 ≤ u) :
      f 1 + f 2 + (∑ q ∈ Ico 3 u, f q) = ∑ q ∈ Ico 1 u, f q := by
    have pair : f 1 + f 2 = ∑ q ∈ Ico 1 3, f q := by
      rw [show Ico (1:ℕ) 3 = {1,2} by decide,sum_insert (by decide),sum_singleton]
    exact (congrArg (fun x => x + (∑ q ∈ Ico 3 u, f q)) pair).trans
      (sum_Ico_consecutive f (by decide) hu)
  exact (separate term 100000 (by decide)).trans_le all_cost

#print axioms priced_sum
end RecordPacking.Window
