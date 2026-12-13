import Ord9x1
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight9_89996 : Clear 9 89996 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight9_89997 : Clear 9 89997 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight9_89998 : Clear 9 89998 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight9_899997 : Clear 9 899997 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight9_899998 : Clear 9 899998 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight9_8999997 : Clear 9 8999997 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight9_8999998 : Clear 9 8999998 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight9_8999999 : Clear 9 8999999 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight9_899999 : Clear 9 899999 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [8999997,8999998,8999999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight9_8999997
  · exact tight9_8999998
  · exact tight9_8999999

theorem tight9_89999 : Clear 9 89999 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [899997,899998,899999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight9_899997
  · exact tight9_899998
  · exact tight9_899999

theorem tight9_8999 : Clear 9 8999 3 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [89996,89997,89998,89999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact tight9_89996
  · exact tight9_89997
  · exact tight9_89998
  · exact tight9_89999

theorem tight9_899 : Clear 9 899 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [8996,8997,8998,8999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact tight9_8996
  · exact tight9_8997
  · exact tight9_8998
  · exact tight9_8999

theorem tight9_89 : Clear 9 89 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [893,894,895,896,897,898,899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tight9_893
  · exact tight9_894
  · exact tight9_895
  · exact tight9_896
  · exact tight9_897
  · exact tight9_898
  · exact tight9_899

theorem tight9_8 : Clear 9 8 0 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [80,81,82,83,84,85,86,87,88,89] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tight9_80
  · exact tight9_81
  · exact tight9_82
  · exact tight9_83
  · exact tight9_84
  · exact tight9_85
  · exact tight9_86
  · exact tight9_87
  · exact tight9_88
  · exact tight9_89

theorem ordinary9 : Link.Row 9 := full_row tight9_8
#print axioms ordinary9
end RecordPacking.Matrix
