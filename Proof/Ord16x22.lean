import Ord16x21
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight16_159977 : Clear 16 159977 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1599795 : Clear 16 1599795 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1599797 : Clear 16 1599797 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15997997 : Clear 16 15997997 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15997999 : Clear 16 15997999 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1599799 : Clear 16 1599799 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15997997,15997999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight16_15997997
  · exact tight16_15997999

theorem tight16_159979 : Clear 16 159979 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [1599795,1599797,1599799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight16_1599795
  · exact tight16_1599797
  · exact tight16_1599799

theorem tight16_15997 : Clear 16 15997 3 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [159975,159977,159979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight16_159975
  · exact tight16_159977
  · exact tight16_159979

#print axioms tight16_15997
end RecordPacking.Matrix
