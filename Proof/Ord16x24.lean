import Ord16x23
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight16_159995 : Clear 16 159995 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [1599955,1599957,1599959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight16_1599955
  · exact tight16_1599957
  · exact tight16_1599959

theorem tight16_1599975 : Clear 16 1599975 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1599977 : Clear 16 1599977 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15999797 : Clear 16 15999797 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15999799 : Clear 16 15999799 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1599979 : Clear 16 1599979 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15999797,15999799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight16_15999797
  · exact tight16_15999799

theorem tight16_159997 : Clear 16 159997 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [1599975,1599977,1599979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight16_1599975
  · exact tight16_1599977
  · exact tight16_1599979

theorem tight16_159998 : Clear 16 159998 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms tight16_159998
end RecordPacking.Matrix
