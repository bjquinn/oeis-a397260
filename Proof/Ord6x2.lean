import Ord6x1
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight6_5977 : Clear 6 5977 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_5978 : Clear 6 5978 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_5979 : Clear 6 5979 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_597 : Clear 6 597 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [5977,5978,5979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight6_5977
  · exact tight6_5978
  · exact tight6_5979

theorem tight6_5987 : Clear 6 5987 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_5989 : Clear 6 5989 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_598 : Clear 6 598 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [5987,5989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight6_5987
  · exact tight6_5989

theorem tight6_5995 : Clear 6 5995 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_5996 : Clear 6 5996 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_5997 : Clear 6 5997 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms tight6_5997
end RecordPacking.Matrix
