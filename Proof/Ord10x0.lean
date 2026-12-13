import FoldBranch
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight10_90 : Clear 10 90 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight10_919 : Clear 10 919 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight10_91 : Clear 10 91 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [919] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight10_919

theorem tight10_92 : Clear 10 92 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight10_935 : Clear 10 935 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight10_937 : Clear 10 937 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight10_939 : Clear 10 939 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight10_93 : Clear 10 93 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [935,937,939] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight10_935
  · exact tight10_937
  · exact tight10_939

theorem tight10_946 : Clear 10 946 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight10_947 : Clear 10 947 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight10_948 : Clear 10 948 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight10_949 : Clear 10 949 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight10_94 : Clear 10 94 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [946,947,948,949] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact tight10_946
  · exact tight10_947
  · exact tight10_948
  · exact tight10_949

theorem tight10_953 : Clear 10 953 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight10_955 : Clear 10 955 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight10_956 : Clear 10 956 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight10_9579 : Clear 10 9579 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_957 : Clear 10 957 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9579] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight10_9579

theorem tight10_9587 : Clear 10 9587 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_958 : Clear 10 958 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9587] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight10_9587

theorem tight10_9595 : Clear 10 9595 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9597 : Clear 10 9597 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9598 : Clear 10 9598 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_95997 : Clear 10 95997 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms tight10_95997
end RecordPacking.Matrix
