import Ord16x1
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight16_1533 : Clear 16 1533 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_1534 : Clear 16 1534 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_15359 : Clear 16 15359 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1535 : Clear 16 1535 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15359] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight16_15359

theorem tight16_1537 : Clear 16 1537 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_1538 : Clear 16 1538 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_15395 : Clear 16 15395 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15397 : Clear 16 15397 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15399 : Clear 16 15399 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1539 : Clear 16 1539 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15395,15397,15399] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight16_15395
  · exact tight16_15397
  · exact tight16_15399

#print axioms tight16_1539
end RecordPacking.Matrix
