import Ord10x8
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight10_9989999 : Clear 10 9989999 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_998999 : Clear 10 998999 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9989997,9989998,9989999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight10_9989997
  · exact tight10_9989998
  · exact tight10_9989999

theorem tight10_99899 : Clear 10 99899 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [998997,998998,998999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight10_998997
  · exact tight10_998998
  · exact tight10_998999

theorem tight10_9989 : Clear 10 9989 3 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [99897,99898,99899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight10_99897
  · exact tight10_99898
  · exact tight10_99899

theorem tight10_998 : Clear 10 998 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9987,9988,9989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight10_9987
  · exact tight10_9988
  · exact tight10_9989

theorem tight10_9993 : Clear 10 9993 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_99957 : Clear 10 99957 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_99959 : Clear 10 99959 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9995 : Clear 10 9995 3 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [99957,99959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight10_99957
  · exact tight10_99959

theorem tight10_9996 : Clear 10 9996 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_99977 : Clear 10 99977 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_99978 : Clear 10 99978 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_999797 : Clear 10 999797 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_999798 : Clear 10 999798 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9997997 : Clear 10 9997997 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms tight10_9997997
end RecordPacking.Matrix
