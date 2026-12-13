import Ord8x3
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight8_7995 : Clear 8 7995 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_7996 : Clear 8 7996 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_79977 : Clear 8 79977 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_799797 : Clear 8 799797 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_7997997 : Clear 8 7997997 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_7997999 : Clear 8 7997999 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_799799 : Clear 8 799799 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [7997997,7997999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight8_7997997
  · exact tight8_7997999

theorem tight8_79979 : Clear 8 79979 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [799797,799799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight8_799797
  · exact tight8_799799

theorem tight8_7997 : Clear 8 7997 3 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [79977,79979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight8_79977
  · exact tight8_79979

theorem tight8_79989 : Clear 8 79989 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_7998 : Clear 8 7998 3 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [79989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight8_79989

theorem tight8_79995 : Clear 8 79995 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_799977 : Clear 8 799977 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_7999797 : Clear 8 7999797 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_7999799 : Clear 8 7999799 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_799979 : Clear 8 799979 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [7999797,7999799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight8_7999797
  · exact tight8_7999799

theorem tight8_79997 : Clear 8 79997 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [799977,799979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight8_799977
  · exact tight8_799979

#print axioms tight8_79997
end RecordPacking.Matrix
