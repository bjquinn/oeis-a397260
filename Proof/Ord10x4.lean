import Ord10x3
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight10_9799998 : Clear 10 9799998 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9799999 : Clear 10 9799999 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_979999 : Clear 10 979999 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9799997,9799998,9799999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight10_9799997
  · exact tight10_9799998
  · exact tight10_9799999

theorem tight10_97999 : Clear 10 97999 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [979997,979998,979999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight10_979997
  · exact tight10_979998
  · exact tight10_979999

theorem tight10_9799 : Clear 10 9799 3 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [97995,97997,97998,97999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact tight10_97995
  · exact tight10_97997
  · exact tight10_97998
  · exact tight10_97999

theorem tight10_979 : Clear 10 979 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9795,9796,9797,9798,9799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact tight10_9795
  · exact tight10_9796
  · exact tight10_9797
  · exact tight10_9798
  · exact tight10_9799

theorem tight10_97 : Clear 10 97 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [973,974,975,976,977,978,979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tight10_973
  · exact tight10_974
  · exact tight10_975
  · exact tight10_976
  · exact tight10_977
  · exact tight10_978
  · exact tight10_979

theorem tight10_983 : Clear 10 983 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight10_984 : Clear 10 984 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight10_985 : Clear 10 985 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight10_9869 : Clear 10 9869 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_986 : Clear 10 986 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9869] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight10_9869

theorem tight10_9877 : Clear 10 9877 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9878 : Clear 10 9878 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9879 : Clear 10 9879 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_987 : Clear 10 987 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9877,9878,9879] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight10_9877
  · exact tight10_9878
  · exact tight10_9879

theorem tight10_9887 : Clear 10 9887 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9888 : Clear 10 9888 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms tight10_9888
end RecordPacking.Matrix
