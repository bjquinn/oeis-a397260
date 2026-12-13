import Ord10x1
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight10_9778 : Clear 10 9778 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_97797 : Clear 10 97797 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_977997 : Clear 10 977997 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_977999 : Clear 10 977999 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_97799 : Clear 10 97799 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [977997,977999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight10_977997
  · exact tight10_977999

theorem tight10_9779 : Clear 10 9779 3 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [97797,97799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight10_97797
  · exact tight10_97799

theorem tight10_977 : Clear 10 977 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9777,9778,9779] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight10_9777
  · exact tight10_9778
  · exact tight10_9779

theorem tight10_9788 : Clear 10 9788 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9789 : Clear 10 9789 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_978 : Clear 10 978 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9788,9789] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight10_9788
  · exact tight10_9789

theorem tight10_9795 : Clear 10 9795 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9796 : Clear 10 9796 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_97977 : Clear 10 97977 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_979797 : Clear 10 979797 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9797997 : Clear 10 9797997 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms tight10_9797997
end RecordPacking.Matrix
