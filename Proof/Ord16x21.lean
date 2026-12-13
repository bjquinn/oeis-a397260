import Ord16x20
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight16_1599597 : Clear 16 1599597 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15995995 : Clear 16 15995995 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15995999 : Clear 16 15995999 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1599599 : Clear 16 1599599 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15995995,15995999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight16_15995995
  · exact tight16_15995999

theorem tight16_159959 : Clear 16 159959 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [1599595,1599597,1599599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight16_1599595
  · exact tight16_1599597
  · exact tight16_1599599

theorem tight16_15995 : Clear 16 15995 3 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [159955,159957,159959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight16_159955
  · exact tight16_159957
  · exact tight16_159959

theorem tight16_15996 : Clear 16 15996 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_159975 : Clear 16 159975 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms tight16_159975
end RecordPacking.Matrix
