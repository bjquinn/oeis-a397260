import Ord16x12
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight16_1588 : Clear 16 1588 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_15895 : Clear 16 15895 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15897 : Clear 16 15897 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15898 : Clear 16 15898 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15899 : Clear 16 15899 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1589 : Clear 16 1589 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15895,15897,15898,15899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact tight16_15895
  · exact tight16_15897
  · exact tight16_15898
  · exact tight16_15899

theorem tight16_158 : Clear 16 158 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [1582,1583,1585,1586,1587,1588,1589] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tight16_1582
  · exact tight16_1583
  · exact tight16_1585
  · exact tight16_1586
  · exact tight16_1587
  · exact tight16_1588
  · exact tight16_1589

theorem tight16_1590 : Clear 16 1590 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_15915 : Clear 16 15915 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms tight16_15915
end RecordPacking.Matrix
