import Ord16x4
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight16_15579 : Clear 16 15579 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1557 : Clear 16 1557 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15575,15577,15579] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight16_15575
  · exact tight16_15577
  · exact tight16_15579

theorem tight16_15587 : Clear 16 15587 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15589 : Clear 16 15589 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1558 : Clear 16 1558 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15587,15589] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight16_15587
  · exact tight16_15589

theorem tight16_15591 : Clear 16 15591 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15593 : Clear 16 15593 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms tight16_15593
end RecordPacking.Matrix
