import Ord6x2
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight6_59987 : Clear 6 59987 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_59989 : Clear 6 59989 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_5998 : Clear 6 5998 3 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [59987,59989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight6_59987
  · exact tight6_59989

theorem tight6_59996 : Clear 6 59996 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_59997 : Clear 6 59997 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_59998 : Clear 6 59998 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_599997 : Clear 6 599997 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_599998 : Clear 6 599998 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_5999997 : Clear 6 5999997 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_5999998 : Clear 6 5999998 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_5999999 : Clear 6 5999999 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_599999 : Clear 6 599999 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [5999997,5999998,5999999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight6_5999997
  · exact tight6_5999998
  · exact tight6_5999999

#print axioms tight6_599999
end RecordPacking.Matrix
