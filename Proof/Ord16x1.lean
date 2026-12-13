import Ord16x0
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight16_1517 : Clear 16 1517 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15179] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight16_15179

theorem tight16_1518 : Clear 16 1518 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_15195 : Clear 16 15195 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15197 : Clear 16 15197 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15199 : Clear 16 15199 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1519 : Clear 16 1519 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15195,15197,15199] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight16_15195
  · exact tight16_15197
  · exact tight16_15199

theorem tight16_151 : Clear 16 151 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [1510,1511,1513,1514,1515,1516,1517,1518,1519] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tight16_1510
  · exact tight16_1511
  · exact tight16_1513
  · exact tight16_1514
  · exact tight16_1515
  · exact tight16_1516
  · exact tight16_1517
  · exact tight16_1518
  · exact tight16_1519

theorem tight16_1527 : Clear 16 1527 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_1528 : Clear 16 1528 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_1529 : Clear 16 1529 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_152 : Clear 16 152 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [1527,1528,1529] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight16_1527
  · exact tight16_1528
  · exact tight16_1529

theorem tight16_1531 : Clear 16 1531 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

#print axioms tight16_1531
end RecordPacking.Matrix
