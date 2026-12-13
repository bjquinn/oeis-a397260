import Ord16x9
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight16_1577 : Clear 16 1577 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15775,15777,15779] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight16_15775
  · exact tight16_15777
  · exact tight16_15779

theorem tight16_15787 : Clear 16 15787 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15789 : Clear 16 15789 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1578 : Clear 16 1578 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15787,15789] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight16_15787
  · exact tight16_15789

theorem tight16_15791 : Clear 16 15791 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15795 : Clear 16 15795 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15797 : Clear 16 15797 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms tight16_15797
end RecordPacking.Matrix
