import Ord10x2
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight10_9797999 : Clear 10 9797999 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_979799 : Clear 10 979799 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9797997,9797999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight10_9797997
  · exact tight10_9797999

theorem tight10_97979 : Clear 10 97979 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [979797,979799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight10_979797
  · exact tight10_979799

theorem tight10_9797 : Clear 10 9797 3 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [97977,97979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight10_97977
  · exact tight10_97979

theorem tight10_9798 : Clear 10 9798 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_97995 : Clear 10 97995 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_979977 : Clear 10 979977 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_979979 : Clear 10 979979 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_97997 : Clear 10 97997 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [979977,979979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight10_979977
  · exact tight10_979979

theorem tight10_97998 : Clear 10 97998 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9799977 : Clear 10 9799977 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9799979 : Clear 10 9799979 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_979997 : Clear 10 979997 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9799977,9799979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight10_9799977
  · exact tight10_9799979

theorem tight10_979998 : Clear 10 979998 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9799997 : Clear 10 9799997 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms tight10_9799997
end RecordPacking.Matrix
