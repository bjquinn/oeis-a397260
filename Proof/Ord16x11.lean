import Ord16x10
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight16_15798 : Clear 16 15798 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_157995 : Clear 16 157995 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_157997 : Clear 16 157997 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1579997 : Clear 16 1579997 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15799997 : Clear 16 15799997 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15799999 : Clear 16 15799999 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1579999 : Clear 16 1579999 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15799997,15799999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight16_15799997
  · exact tight16_15799999

theorem tight16_157999 : Clear 16 157999 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [1579997,1579999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight16_1579997
  · exact tight16_1579999

#print axioms tight16_157999
end RecordPacking.Matrix
