import Ord8x0
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight8_778 : Clear 8 778 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [7789] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight8_7789

theorem tight8_7796 : Clear 8 7796 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_7797 : Clear 8 7797 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_7798 : Clear 8 7798 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_77997 : Clear 8 77997 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_77998 : Clear 8 77998 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_779997 : Clear 8 779997 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_779998 : Clear 8 779998 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_7799997 : Clear 8 7799997 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_7799998 : Clear 8 7799998 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_7799999 : Clear 8 7799999 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_779999 : Clear 8 779999 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [7799997,7799998,7799999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight8_7799997
  · exact tight8_7799998
  · exact tight8_7799999

theorem tight8_77999 : Clear 8 77999 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [779997,779998,779999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight8_779997
  · exact tight8_779998
  · exact tight8_779999

theorem tight8_7799 : Clear 8 7799 3 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [77997,77998,77999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight8_77997
  · exact tight8_77998
  · exact tight8_77999

theorem tight8_779 : Clear 8 779 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [7796,7797,7798,7799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact tight8_7796
  · exact tight8_7797
  · exact tight8_7798
  · exact tight8_7799

theorem tight8_77 : Clear 8 77 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [773,774,775,776,777,778,779] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tight8_773
  · exact tight8_774
  · exact tight8_775
  · exact tight8_776
  · exact tight8_777
  · exact tight8_778
  · exact tight8_779

#print axioms tight8_77
end RecordPacking.Matrix
