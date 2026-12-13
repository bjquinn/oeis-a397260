import Ord10x0
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight10_95998 : Clear 10 95998 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_95999 : Clear 10 95999 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9599 : Clear 10 9599 3 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [95997,95998,95999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight10_95997
  · exact tight10_95998
  · exact tight10_95999

theorem tight10_959 : Clear 10 959 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9595,9597,9598,9599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact tight10_9595
  · exact tight10_9597
  · exact tight10_9598
  · exact tight10_9599

theorem tight10_95 : Clear 10 95 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [953,955,956,957,958,959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact tight10_953
  · exact tight10_955
  · exact tight10_956
  · exact tight10_957
  · exact tight10_958
  · exact tight10_959

theorem tight10_965 : Clear 10 965 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight10_967 : Clear 10 967 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight10_9689 : Clear 10 9689 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_968 : Clear 10 968 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9689] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight10_9689

theorem tight10_9699 : Clear 10 9699 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_969 : Clear 10 969 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9699] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight10_9699

theorem tight10_96 : Clear 10 96 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [965,967,968,969] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact tight10_965
  · exact tight10_967
  · exact tight10_968
  · exact tight10_969

theorem tight10_973 : Clear 10 973 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight10_974 : Clear 10 974 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight10_9759 : Clear 10 9759 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_975 : Clear 10 975 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9759] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight10_9759

theorem tight10_9769 : Clear 10 9769 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_976 : Clear 10 976 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9769] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight10_9769

theorem tight10_9777 : Clear 10 9777 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms tight10_9777
end RecordPacking.Matrix
