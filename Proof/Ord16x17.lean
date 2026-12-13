import Ord16x16
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight16_15959997 : Clear 16 15959997 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15959999 : Clear 16 15959999 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1595999 : Clear 16 1595999 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15959995,15959997,15959999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight16_15959995
  · exact tight16_15959997
  · exact tight16_15959999

theorem tight16_159599 : Clear 16 159599 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [1595995,1595997,1595999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight16_1595995
  · exact tight16_1595997
  · exact tight16_1595999

theorem tight16_15959 : Clear 16 15959 3 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [159595,159597,159598,159599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact tight16_159595
  · exact tight16_159597
  · exact tight16_159598
  · exact tight16_159599

theorem tight16_1595 : Clear 16 1595 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15951,15953,15955,15957,15958,15959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact tight16_15951
  · exact tight16_15953
  · exact tight16_15955
  · exact tight16_15957
  · exact tight16_15958
  · exact tight16_15959

theorem tight16_1596 : Clear 16 1596 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_15973 : Clear 16 15973 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15975 : Clear 16 15975 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms tight16_15975
end RecordPacking.Matrix
