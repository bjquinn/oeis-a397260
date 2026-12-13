import Ord8x2
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight8_7977 : Clear 8 7977 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_7978 : Clear 8 7978 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_79797 : Clear 8 79797 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_79798 : Clear 8 79798 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_797997 : Clear 8 797997 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_7979997 : Clear 8 7979997 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_7979999 : Clear 8 7979999 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_797999 : Clear 8 797999 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [7979997,7979999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight8_7979997
  · exact tight8_7979999

theorem tight8_79799 : Clear 8 79799 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [797997,797999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight8_797997
  · exact tight8_797999

theorem tight8_7979 : Clear 8 7979 3 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [79797,79798,79799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight8_79797
  · exact tight8_79798
  · exact tight8_79799

theorem tight8_797 : Clear 8 797 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [7975,7977,7978,7979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact tight8_7975
  · exact tight8_7977
  · exact tight8_7978
  · exact tight8_7979

theorem tight8_7987 : Clear 8 7987 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_7988 : Clear 8 7988 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_79899 : Clear 8 79899 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_7989 : Clear 8 7989 3 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [79899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight8_79899

theorem tight8_798 : Clear 8 798 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [7987,7988,7989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight8_7987
  · exact tight8_7988
  · exact tight8_7989

#print axioms tight8_798
end RecordPacking.Matrix
