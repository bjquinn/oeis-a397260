import Ord10x10
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight10_999977 : Clear 10 999977 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_999978 : Clear 10 999978 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9999797 : Clear 10 9999797 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9999798 : Clear 10 9999798 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9999799 : Clear 10 9999799 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_999979 : Clear 10 999979 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9999797,9999798,9999799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight10_9999797
  · exact tight10_9999798
  · exact tight10_9999799

theorem tight10_99997 : Clear 10 99997 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [999977,999978,999979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight10_999977
  · exact tight10_999978
  · exact tight10_999979

theorem tight10_999987 : Clear 10 999987 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_999988 : Clear 10 999988 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9999897 : Clear 10 9999897 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9999898 : Clear 10 9999898 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9999899 : Clear 10 9999899 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_999989 : Clear 10 999989 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9999897,9999898,9999899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight10_9999897
  · exact tight10_9999898
  · exact tight10_9999899

theorem tight10_99998 : Clear 10 99998 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [999987,999988,999989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight10_999987
  · exact tight10_999988
  · exact tight10_999989

theorem tight10_999995 : Clear 10 999995 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_999996 : Clear 10 999996 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms tight10_999996
end RecordPacking.Matrix
