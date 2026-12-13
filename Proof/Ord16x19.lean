import Ord16x18
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight16_15979997 : Clear 16 15979997 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15979999 : Clear 16 15979999 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1597999 : Clear 16 1597999 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15979997,15979999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight16_15979997
  · exact tight16_15979999

theorem tight16_159799 : Clear 16 159799 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [1597995,1597997,1597999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight16_1597995
  · exact tight16_1597997
  · exact tight16_1597999

theorem tight16_15979 : Clear 16 15979 3 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [159795,159797,159799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight16_159795
  · exact tight16_159797
  · exact tight16_159799

theorem tight16_1597 : Clear 16 1597 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15973,15975,15977,15978,15979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact tight16_15973
  · exact tight16_15975
  · exact tight16_15977
  · exact tight16_15978
  · exact tight16_15979

theorem tight16_15987 : Clear 16 15987 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15989 : Clear 16 15989 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms tight16_15989
end RecordPacking.Matrix
