import Ord16x14
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight16_15947 : Clear 16 15947 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1594 : Clear 16 1594 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15947] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight16_15947

theorem tight16_15951 : Clear 16 15951 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15953 : Clear 16 15953 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15955 : Clear 16 15955 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15957 : Clear 16 15957 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms tight16_15957
end RecordPacking.Matrix
