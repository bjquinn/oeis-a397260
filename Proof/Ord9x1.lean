import Ord9x0
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight9_889 : Clear 9 889 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [8899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight9_8899

theorem tight9_88 : Clear 9 88 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [886,887,888,889] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact tight9_886
  · exact tight9_887
  · exact tight9_888
  · exact tight9_889

theorem tight9_893 : Clear 9 893 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight9_894 : Clear 9 894 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight9_895 : Clear 9 895 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight9_8969 : Clear 9 8969 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight9_896 : Clear 9 896 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [8969] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight9_8969

theorem tight9_8979 : Clear 9 8979 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight9_897 : Clear 9 897 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [8979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight9_8979

theorem tight9_8987 : Clear 9 8987 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight9_8988 : Clear 9 8988 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight9_8989 : Clear 9 8989 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight9_898 : Clear 9 898 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [8987,8988,8989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight9_8987
  · exact tight9_8988
  · exact tight9_8989

theorem tight9_8996 : Clear 9 8996 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight9_8997 : Clear 9 8997 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight9_8998 : Clear 9 8998 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms tight9_8998
end RecordPacking.Matrix
