import Ord10x11
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight10_9999977 : Clear 10 9999977 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9999978 : Clear 10 9999978 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9999979 : Clear 10 9999979 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_999997 : Clear 10 999997 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9999977,9999978,9999979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight10_9999977
  · exact tight10_9999978
  · exact tight10_9999979

theorem tight10_9999987 : Clear 10 9999987 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9999988 : Clear 10 9999988 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9999989 : Clear 10 9999989 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_999998 : Clear 10 999998 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9999987,9999988,9999989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight10_9999987
  · exact tight10_9999988
  · exact tight10_9999989

theorem tight10_9999995 : Clear 10 9999995 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9999996 : Clear 10 9999996 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9999997 : Clear 10 9999997 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9999998 : Clear 10 9999998 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms tight10_9999998
end RecordPacking.Matrix
