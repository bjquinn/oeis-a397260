import Ord8x1
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight8_785 : Clear 8 785 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight8_786 : Clear 8 786 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight8_7879 : Clear 8 7879 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_787 : Clear 8 787 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [7879] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight8_7879

theorem tight8_7889 : Clear 8 7889 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_788 : Clear 8 788 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [7889] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight8_7889

theorem tight8_7897 : Clear 8 7897 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_7898 : Clear 8 7898 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_7899 : Clear 8 7899 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_789 : Clear 8 789 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [7897,7898,7899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight8_7897
  · exact tight8_7898
  · exact tight8_7899

theorem tight8_78 : Clear 8 78 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [785,786,787,788,789] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact tight8_785
  · exact tight8_786
  · exact tight8_787
  · exact tight8_788
  · exact tight8_789

theorem tight8_791 : Clear 8 791 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight8_793 : Clear 8 793 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight8_794 : Clear 8 794 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight8_7959 : Clear 8 7959 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_795 : Clear 8 795 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [7959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight8_7959

theorem tight8_7969 : Clear 8 7969 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_796 : Clear 8 796 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [7969] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight8_7969

theorem tight8_7975 : Clear 8 7975 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms tight8_7975
end RecordPacking.Matrix
