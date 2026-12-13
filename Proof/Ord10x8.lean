import Ord10x7
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight10_9979998 : Clear 10 9979998 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9979999 : Clear 10 9979999 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_997999 : Clear 10 997999 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9979997,9979998,9979999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight10_9979997
  · exact tight10_9979998
  · exact tight10_9979999

theorem tight10_99799 : Clear 10 99799 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [997997,997998,997999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight10_997997
  · exact tight10_997998
  · exact tight10_997999

theorem tight10_9979 : Clear 10 9979 3 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [99795,99797,99798,99799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact tight10_99795
  · exact tight10_99797
  · exact tight10_99798
  · exact tight10_99799

theorem tight10_997 : Clear 10 997 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9975,9976,9977,9978,9979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact tight10_9975
  · exact tight10_9976
  · exact tight10_9977
  · exact tight10_9978
  · exact tight10_9979

theorem tight10_9987 : Clear 10 9987 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9988 : Clear 10 9988 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_99897 : Clear 10 99897 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_99898 : Clear 10 99898 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_998997 : Clear 10 998997 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_998998 : Clear 10 998998 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9989997 : Clear 10 9989997 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9989998 : Clear 10 9989998 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms tight10_9989998
end RecordPacking.Matrix
