import Ord10x9
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight10_9997998 : Clear 10 9997998 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9997999 : Clear 10 9997999 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_999799 : Clear 10 999799 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9997997,9997998,9997999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight10_9997997
  · exact tight10_9997998
  · exact tight10_9997999

theorem tight10_99979 : Clear 10 99979 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [999797,999798,999799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight10_999797
  · exact tight10_999798
  · exact tight10_999799

theorem tight10_9997 : Clear 10 9997 3 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [99977,99978,99979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight10_99977
  · exact tight10_99978
  · exact tight10_99979

theorem tight10_99987 : Clear 10 99987 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_99988 : Clear 10 99988 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_999897 : Clear 10 999897 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_999898 : Clear 10 999898 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9998997 : Clear 10 9998997 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9998998 : Clear 10 9998998 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9998999 : Clear 10 9998999 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_999899 : Clear 10 999899 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9998997,9998998,9998999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight10_9998997
  · exact tight10_9998998
  · exact tight10_9998999

theorem tight10_99989 : Clear 10 99989 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [999897,999898,999899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight10_999897
  · exact tight10_999898
  · exact tight10_999899

theorem tight10_9998 : Clear 10 9998 3 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [99987,99988,99989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight10_99987
  · exact tight10_99988
  · exact tight10_99989

theorem tight10_99995 : Clear 10 99995 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_99996 : Clear 10 99996 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms tight10_99996
end RecordPacking.Matrix
