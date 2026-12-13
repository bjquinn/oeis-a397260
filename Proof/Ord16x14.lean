import Ord16x13
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight16_15917 : Clear 16 15917 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15919 : Clear 16 15919 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1591 : Clear 16 1591 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15915,15917,15919] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight16_15915
  · exact tight16_15917
  · exact tight16_15919

theorem tight16_1592 : Clear 16 1592 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight16_15935 : Clear 16 15935 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15937 : Clear 16 15937 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15939 : Clear 16 15939 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1593 : Clear 16 1593 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15935,15937,15939] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight16_15935
  · exact tight16_15937
  · exact tight16_15939

#print axioms tight16_1593
end RecordPacking.Matrix
