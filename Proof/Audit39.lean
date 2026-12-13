import Record39
import Thin4
import Thin5
import Thin11
import Thin13
namespace OMA.S_oeis_a397260
open RecordPacking.Finite
open RecordPacking.Short.Fixed.Frontier
open RecordPacking.Short.Fixed.Frontier.Link

/-- The sole hypothesis deals with the six finite scales 9 through 14. -/
theorem latest_eight (scores : NineOn) :
    (∀ k : ℕ, IsRecord (8 * 10 ^ k - 2)) ∧
    (∀ k : ℕ, IsRecord (16 * 10 ^ k - 4)) ∧
    (∀ k : ℕ, 1 ≤ k → IsRecord (10 ^ k - 4)) ∧
    (∀ k : ℕ, 1 ≤ k → IsRecord (6 * 10 ^ k - 12)) ∧
    (∀ k : ℕ, 4 < k → IsRecord (10 ^ k - 2)) :=
  after_eight scores

#print axioms RecordPacking.Strips.first_scales
#print axioms RecordPacking.Quarter.Next.scale_six
#print axioms RecordPacking.Quarter.Last.scale_seven
#print axioms before_five
#print axioms band_eleven
#print axioms RecordPacking.Matrix.thirteen
#print axioms RecordPacking.Matrix.band7
#print axioms RecordPacking.Matrix.band12
#print axioms RecordPacking.Matrix.band14
#print axioms RecordPacking.Matrix.band15
#print axioms RecordPacking.Thin.thin4
#print axioms RecordPacking.Thin.thin5
#print axioms RecordPacking.Thin.thin11
#print axioms RecordPacking.Thin.thin13
#print axioms all_payments
#print axioms far_all
#print axioms scale_eight
#print axioms latest_eight
end OMA.S_oeis_a397260
