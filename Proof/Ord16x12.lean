import Ord16x11
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight16_15799 : Clear 16 15799 3 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [157995,157997,157999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight16_157995
  · exact tight16_157997
  · exact tight16_157999

theorem tight16_1579 : Clear 16 1579 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15791,15795,15797,15798,15799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact tight16_15791
  · exact tight16_15795
  · exact tight16_15797
  · exact tight16_15798
  · exact tight16_15799

theorem tight16_157 : Clear 16 157 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [1571,1572,1573,1574,1575,1576,1577,1578,1579] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tight16_1571
  · exact tight16_1572
  · exact tight16_1573
  · exact tight16_1574
  · exact tight16_1575
  · exact tight16_1576
  · exact tight16_1577
  · exact tight16_1578
  · exact tight16_1579

theorem tight16_1582 : Clear 16 1582 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_15839 : Clear 16 15839 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1583 : Clear 16 1583 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15839] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight16_15839

theorem tight16_1585 : Clear 16 1585 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_1586 : Clear 16 1586 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_15875 : Clear 16 15875 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15879 : Clear 16 15879 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1587 : Clear 16 1587 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15875,15879] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight16_15875
  · exact tight16_15879

#print axioms tight16_1587
end RecordPacking.Matrix
