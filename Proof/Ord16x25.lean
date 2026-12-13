import Ord16x24
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight16_1599995 : Clear 16 1599995 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15999977 : Clear 16 15999977 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15999979 : Clear 16 15999979 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1599997 : Clear 16 1599997 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15999977,15999979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight16_15999977
  · exact tight16_15999979

theorem tight16_1599998 : Clear 16 1599998 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15999995 : Clear 16 15999995 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms tight16_15999995
end RecordPacking.Matrix
