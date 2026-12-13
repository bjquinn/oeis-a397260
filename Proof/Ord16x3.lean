import Ord16x2
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight16_153 : Clear 16 153 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [1531,1533,1534,1535,1537,1538,1539] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tight16_1531
  · exact tight16_1533
  · exact tight16_1534
  · exact tight16_1535
  · exact tight16_1537
  · exact tight16_1538
  · exact tight16_1539

theorem tight16_1543 : Clear 16 1543 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_1545 : Clear 16 1545 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_1546 : Clear 16 1546 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_15479 : Clear 16 15479 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1547 : Clear 16 1547 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15479] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight16_15479

theorem tight16_1548 : Clear 16 1548 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_1549 : Clear 16 1549 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_154 : Clear 16 154 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [1543,1545,1546,1547,1548,1549] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact tight16_1543
  · exact tight16_1545
  · exact tight16_1546
  · exact tight16_1547
  · exact tight16_1548
  · exact tight16_1549

theorem tight16_1550 : Clear 16 1550 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_15519 : Clear 16 15519 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1551 : Clear 16 1551 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15519] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight16_15519

theorem tight16_1552 : Clear 16 1552 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_15539 : Clear 16 15539 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms tight16_15539
end RecordPacking.Matrix
