import Pair996
import Pair999
namespace RecordPacking.Window
open Finset Strips
set_option maxRecDepth 8000

theorem plus_more {term : ℕ → ℕ} {a b c d : ℕ} (h : (∑ q ∈ Ico 1 a, term q) = c)
    (h1 : total term a 13 = d) (ha : 1 ≤ a) (hb : a + 2^13 = b) :
    (∑ q ∈ Ico 1 b, term q) = c + d := by
  rw [total_eq,hb] at h1
  rw [← sum_Ico_consecutive term ha (by omega : a ≤ b),h,h1]


theorem add_pair (f : ℕ → ℕ) (u : ℕ) (hu : 3 ≤ u) :
    f 1 + f 2 + (∑ q ∈ Ico 3 u, f q) = ∑ q ∈ Ico 1 u, f q := by
  have pair : f 1 + f 2 = ∑ q ∈ Ico 1 3, f q := by
    rw [show Ico (1:ℕ) 3 = {1,2} by decide,sum_insert (by decide),sum_singleton]
  exact (congrArg (fun x => x + (∑ q ∈ Ico 3 u, f q)) pair).trans
    (sum_Ico_consecutive f (by decide) hu)

theorem all_cost996 : (∑ q ∈ Ico 1 100000, boundTerm 5999999 w996 q) ≤ 11197977002108442 := by
  have h0 : (∑ q ∈ Ico 1 8193, boundTerm 5999999 w996 q) = 11136269296664586 := by rw [← show 1+2^13=(8193:ℕ) by decide,← total_eq]; exact line996_0
  have h1 : (∑ q ∈ Ico 1 16385, boundTerm 5999999 w996 q) = 11158379856782595 := plus_more h0 line996_1 (by decide) (by decide)
  have h2 : (∑ q ∈ Ico 1 24577, boundTerm 5999999 w996 q) = 11168423128531134 := plus_more h1 line996_2 (by decide) (by decide)
  have h3 : (∑ q ∈ Ico 1 32769, boundTerm 5999999 w996 q) = 11172407192488773 := plus_more h2 line996_3 (by decide) (by decide)
  have h4 : (∑ q ∈ Ico 1 40961, boundTerm 5999999 w996 q) = 11176497149826573 := plus_more h3 line996_4 (by decide) (by decide)
  have h5 : (∑ q ∈ Ico 1 49153, boundTerm 5999999 w996 q) = 11178223422338097 := plus_more h4 line996_5 (by decide) (by decide)
  have h6 : (∑ q ∈ Ico 1 57345, boundTerm 5999999 w996 q) = 11178572473218033 := plus_more h5 line996_6 (by decide) (by decide)
  have h7 : (∑ q ∈ Ico 1 65537, boundTerm 5999999 w996 q) = 11183053748016501 := plus_more h6 line996_7 (by decide) (by decide)
  have h8 : (∑ q ∈ Ico 1 73729, boundTerm 5999999 w996 q) = 11187560948060322 := plus_more h7 line996_8 (by decide) (by decide)
  have h9 : (∑ q ∈ Ico 1 81921, boundTerm 5999999 w996 q) = 11192096877904827 := plus_more h8 line996_9 (by decide) (by decide)
  have h10 : (∑ q ∈ Ico 1 90113, boundTerm 5999999 w996 q) = 11195887809983148 := plus_more h9 line996_10 (by decide) (by decide)
  have h11 : (∑ q ∈ Ico 1 98305, boundTerm 5999999 w996 q) = 11197977002108442 := plus_more h10 line996_11 (by decide) (by decide)
  have h12 : (∑ q ∈ Ico 1 106497, boundTerm 5999999 w996 q) = 11197977002108442 := plus_more h11 line996_12 (by decide) (by decide)
  exact (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (le_refl _) (by decide : 100000 ≤ (106497:ℕ)))
    (fun _ _ _ => Nat.zero_le _)).trans_eq h12

#print axioms all_cost996

theorem all_cost999 : (∑ q ∈ Ico 1 100000, boundTerm 9999999 w999 q) ≤ 16765390751731587 := by
  have h0 : (∑ q ∈ Ico 1 8193, boundTerm 9999999 w999 q) = 16730085691770606 := by rw [← show 1+2^13=(8193:ℕ) by decide,← total_eq]; exact line999_0
  have h1 : (∑ q ∈ Ico 1 16385, boundTerm 9999999 w999 q) = 16743369728564883 := plus_more h0 line999_1 (by decide) (by decide)
  have h2 : (∑ q ∈ Ico 1 24577, boundTerm 9999999 w999 q) = 16751404612887993 := plus_more h1 line999_2 (by decide) (by decide)
  have h3 : (∑ q ∈ Ico 1 32769, boundTerm 9999999 w999 q) = 16755450367687065 := plus_more h2 line999_3 (by decide) (by decide)
  have h4 : (∑ q ∈ Ico 1 40961, boundTerm 9999999 w999 q) = 16759211707759923 := plus_more h3 line999_4 (by decide) (by decide)
  have h5 : (∑ q ∈ Ico 1 49153, boundTerm 9999999 w999 q) = 16760119172804505 := plus_more h4 line999_5 (by decide) (by decide)
  have h6 : (∑ q ∈ Ico 1 57345, boundTerm 9999999 w999 q) = 16762395132094068 := plus_more h5 line999_6 (by decide) (by decide)
  have h7 : (∑ q ∈ Ico 1 65537, boundTerm 9999999 w999 q) = 16763867109406152 := plus_more h6 line999_7 (by decide) (by decide)
  have h8 : (∑ q ∈ Ico 1 73729, boundTerm 9999999 w999 q) = 16764723417152313 := plus_more h7 line999_8 (by decide) (by decide)
  have h9 : (∑ q ∈ Ico 1 81921, boundTerm 9999999 w999 q) = 16765184278448001 := plus_more h8 line999_9 (by decide) (by decide)
  have h10 : (∑ q ∈ Ico 1 90113, boundTerm 9999999 w999 q) = 16765390751731587 := plus_more h9 line999_10 (by decide) (by decide)
  have h11 : (∑ q ∈ Ico 1 98305, boundTerm 9999999 w999 q) = 16765390751731587 := plus_more h10 line999_11 (by decide) (by decide)
  have h12 : (∑ q ∈ Ico 1 106497, boundTerm 9999999 w999 q) = 16765390751731587 := plus_more h11 line999_12 (by decide) (by decide)
  exact (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (le_refl _) (by decide : 100000 ≤ (106497:ℕ)))
    (fun _ _ _ => Nat.zero_le _)).trans_eq h12

#print axioms all_cost999

end RecordPacking.Window
