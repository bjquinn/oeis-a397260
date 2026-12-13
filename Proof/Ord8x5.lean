import Ord8x4
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight8_79998 : Clear 8 79998 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_799995 : Clear 8 799995 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_7999979 : Clear 8 7999979 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_799997 : Clear 8 799997 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [7999979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight8_7999979

theorem tight8_799998 : Clear 8 799998 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_7999997 : Clear 8 7999997 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_7999998 : Clear 8 7999998 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_7999999 : Clear 8 7999999 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_799999 : Clear 8 799999 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [7999997,7999998,7999999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight8_7999997
  · exact tight8_7999998
  · exact tight8_7999999

theorem tight8_79999 : Clear 8 79999 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [799995,799997,799998,799999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact tight8_799995
  · exact tight8_799997
  · exact tight8_799998
  · exact tight8_799999

theorem tight8_7999 : Clear 8 7999 3 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [79995,79997,79998,79999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact tight8_79995
  · exact tight8_79997
  · exact tight8_79998
  · exact tight8_79999

theorem tight8_799 : Clear 8 799 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [7995,7996,7997,7998,7999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact tight8_7995
  · exact tight8_7996
  · exact tight8_7997
  · exact tight8_7998
  · exact tight8_7999

theorem tight8_79 : Clear 8 79 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [791,793,794,795,796,797,798,799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tight8_791
  · exact tight8_793
  · exact tight8_794
  · exact tight8_795
  · exact tight8_796
  · exact tight8_797
  · exact tight8_798
  · exact tight8_799

theorem tight8_7 : Clear 8 7 0 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [70,71,72,73,74,75,76,77,78,79] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tight8_70
  · exact tight8_71
  · exact tight8_72
  · exact tight8_73
  · exact tight8_74
  · exact tight8_75
  · exact tight8_76
  · exact tight8_77
  · exact tight8_78
  · exact tight8_79

theorem ordinary8 : Link.Row 8 := full_row tight8_7
#print axioms ordinary8
end RecordPacking.Matrix
