import Ord16x7
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight16_15599 : Clear 16 15599 3 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [155995,155997,155998,155999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact tight16_155995
  · exact tight16_155997
  · exact tight16_155998
  · exact tight16_155999

theorem tight16_1559 : Clear 16 1559 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15591,15593,15595,15597,15598,15599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact tight16_15591
  · exact tight16_15593
  · exact tight16_15595
  · exact tight16_15597
  · exact tight16_15598
  · exact tight16_15599

theorem tight16_155 : Clear 16 155 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [1550,1551,1552,1553,1554,1555,1556,1557,1558,1559] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tight16_1550
  · exact tight16_1551
  · exact tight16_1552
  · exact tight16_1553
  · exact tight16_1554
  · exact tight16_1555
  · exact tight16_1556
  · exact tight16_1557
  · exact tight16_1558
  · exact tight16_1559

theorem tight16_1565 : Clear 16 1565 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_1566 : Clear 16 1566 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_1567 : Clear 16 1567 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_1568 : Clear 16 1568 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_1569 : Clear 16 1569 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_156 : Clear 16 156 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [1565,1566,1567,1568,1569] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact tight16_1565
  · exact tight16_1566
  · exact tight16_1567
  · exact tight16_1568
  · exact tight16_1569

theorem tight16_1571 : Clear 16 1571 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_1572 : Clear 16 1572 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_15739 : Clear 16 15739 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1573 : Clear 16 1573 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15739] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight16_15739

theorem tight16_1574 : Clear 16 1574 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_15755 : Clear 16 15755 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms tight16_15755
end RecordPacking.Matrix
