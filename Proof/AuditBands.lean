import Record34
import FifthFinal
namespace OMA.S_oeis_a397260
open RecordPacking.Short.Fixed.Frontier
open RecordPacking.Short.Fixed.Frontier.Link

/-- Conditional on exactly the three numerical statements named here. -/
theorem latest_bands (scores : EightOn) (rows : TenRows) (payments : FortyNine) :
    (∀ k : ℕ, IsRecord (8 * 10 ^ k - 2)) ∧
    (∀ k : ℕ, IsRecord (16 * 10 ^ k - 4)) ∧
    (∀ k : ℕ, 1 ≤ k → IsRecord (10 ^ k - 4)) ∧
    (∀ k : ℕ, 1 ≤ k → IsRecord (6 * 10 ^ k - 12)) ∧
    (∀ k : ℕ, 4 < k → IsRecord (10 ^ k - 2)) :=
  after_five (accounts (restore_six (restore_seven scores))) rows payments

#print axioms RecordPacking.Strips.first_scales
#print axioms RecordPacking.Quarter.Next.scale_six
#print axioms RecordPacking.Quarter.Last.scale_seven
#print axioms before_five
#print axioms band_eleven
#print axioms latest_bands
end OMA.S_oeis_a397260
