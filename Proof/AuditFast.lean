import SimdFinal
namespace OMA.S_oeis_a397260
open RecordPacking.Short.Fixed.Frontier
open RecordPacking.Short.Fixed.Frontier.Link

/-- Conditional on exactly the three numerical statements named here. -/
theorem latest_fast (scores : EightOn) (rows : TenRows) (payments : TwentyFive) :
    (∀ k : ℕ, IsRecord (8 * 10 ^ k - 2)) ∧
    (∀ k : ℕ, IsRecord (16 * 10 ^ k - 4)) ∧
    (∀ k : ℕ, 1 ≤ k → IsRecord (10 ^ k - 4)) ∧
    (∀ k : ℕ, 1 ≤ k → IsRecord (6 * 10 ^ k - 12)) ∧
    (∀ k : ℕ, 4 < k → IsRecord (10 ^ k - 2)) :=
  after_five (accounts (restore_six (restore_seven scores))) rows (restore_three (restore_groups (restore_mix (restore_Thirty (restore_TwentyFive payments)))))

#print axioms RecordPacking.Strips.first_scales
#print axioms RecordPacking.Quarter.Next.scale_six
#print axioms RecordPacking.Quarter.Last.scale_seven
#print axioms before_five
#print axioms band_eleven
#print axioms RecordPacking.Window.paid
#print axioms RecordPacking.Window.paid996
#print axioms RecordPacking.Window.paid999
#print axioms RecordPacking.Window.paid7997999_998
#print axioms RecordPacking.Window.paid7999799_998
#print axioms RecordPacking.Window.paid7999979_998
#print axioms RecordPacking.Window.paid7999997_998
#print axioms RecordPacking.Window.paid7999999_978
#print axioms RecordPacking.Window.paid9799999_996
#print axioms RecordPacking.Window.paid9899999_988
#print axioms RecordPacking.Window.paid9999999_796
#print axioms RecordPacking.Window.paid7979999_998
#print axioms RecordPacking.Window.paid7999999_988
#print axioms RecordPacking.Window.paid15599999_996
#print axioms RecordPacking.Window.paid15959999_996
#print axioms RecordPacking.Window.paid15979999_996
#print axioms RecordPacking.Window.paid9999998_998
#print axioms RecordPacking.Window.paid9999999_898
#print axioms RecordPacking.Window.paid15999999_796
#print axioms RecordPacking.Simd.paid7799999_998
#print axioms RecordPacking.Simd.paid9989999_998
#print axioms RecordPacking.Simd.paid9998999_998
#print axioms RecordPacking.Simd.paid9999899_998
#print axioms RecordPacking.Simd.paid9999989_998
#print axioms latest_fast
end OMA.S_oeis_a397260
