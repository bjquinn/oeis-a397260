import Ord10x5
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight10_9899999 : Clear 10 9899999 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_989999 : Clear 10 989999 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9899997,9899998,9899999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight10_9899997
  · exact tight10_9899998
  · exact tight10_9899999

theorem tight10_98999 : Clear 10 98999 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [989997,989998,989999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight10_989997
  · exact tight10_989998
  · exact tight10_989999

theorem tight10_9899 : Clear 10 9899 3 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [98997,98998,98999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight10_98997
  · exact tight10_98998
  · exact tight10_98999

theorem tight10_989 : Clear 10 989 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9896,9897,9898,9899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact tight10_9896
  · exact tight10_9897
  · exact tight10_9898
  · exact tight10_9899

theorem tight10_98 : Clear 10 98 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [983,984,985,986,987,988,989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tight10_983
  · exact tight10_984
  · exact tight10_985
  · exact tight10_986
  · exact tight10_987
  · exact tight10_988
  · exact tight10_989

theorem tight10_991 : Clear 10 991 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight10_993 : Clear 10 993 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight10_994 : Clear 10 994 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight10_9957 : Clear 10 9957 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9958 : Clear 10 9958 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9959 : Clear 10 9959 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_995 : Clear 10 995 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9957,9958,9959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight10_9957
  · exact tight10_9958
  · exact tight10_9959

theorem tight10_9969 : Clear 10 9969 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_996 : Clear 10 996 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9969] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight10_9969

theorem tight10_9975 : Clear 10 9975 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9976 : Clear 10 9976 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms tight10_9976
end RecordPacking.Matrix
