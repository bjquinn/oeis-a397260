import FoldBranch
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight9_80 : Clear 9 80 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight9_81 : Clear 9 81 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight9_82 : Clear 9 82 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight9_839 : Clear 9 839 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight9_83 : Clear 9 83 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [839] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight9_839

theorem tight9_84 : Clear 9 84 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight9_857 : Clear 9 857 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight9_859 : Clear 9 859 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight9_85 : Clear 9 85 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [857,859] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight9_857
  · exact tight9_859

theorem tight9_866 : Clear 9 866 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight9_867 : Clear 9 867 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight9_868 : Clear 9 868 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight9_8699 : Clear 9 8699 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight9_869 : Clear 9 869 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [8699] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight9_8699

theorem tight9_86 : Clear 9 86 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [866,867,868,869] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact tight9_866
  · exact tight9_867
  · exact tight9_868
  · exact tight9_869

theorem tight9_875 : Clear 9 875 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight9_877 : Clear 9 877 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight9_878 : Clear 9 878 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight9_8799 : Clear 9 8799 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight9_879 : Clear 9 879 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [8799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight9_8799

theorem tight9_87 : Clear 9 87 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [875,877,878,879] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact tight9_875
  · exact tight9_877
  · exact tight9_878
  · exact tight9_879

theorem tight9_886 : Clear 9 886 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight9_8879 : Clear 9 8879 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight9_887 : Clear 9 887 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [8879] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight9_8879

theorem tight9_8889 : Clear 9 8889 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight9_888 : Clear 9 888 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [8889] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight9_8889

theorem tight9_8899 : Clear 9 8899 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms tight9_8899
end RecordPacking.Matrix
