import Ord10x6
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight10_99777 : Clear 10 99777 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_997797 : Clear 10 997797 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_997799 : Clear 10 997799 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_99779 : Clear 10 99779 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [997797,997799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight10_997797
  · exact tight10_997799

theorem tight10_9977 : Clear 10 9977 3 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [99777,99779] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight10_99777
  · exact tight10_99779

theorem tight10_9978 : Clear 10 9978 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_99795 : Clear 10 99795 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_997977 : Clear 10 997977 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_997979 : Clear 10 997979 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_99797 : Clear 10 99797 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [997977,997979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight10_997977
  · exact tight10_997979

theorem tight10_99798 : Clear 10 99798 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_997997 : Clear 10 997997 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_997998 : Clear 10 997998 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_9979997 : Clear 10 9979997 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms tight10_9979997
end RecordPacking.Matrix
