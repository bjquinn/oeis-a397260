import Ord16x6
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight16_155998 : Clear 16 155998 4 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1559995 : Clear 16 1559995 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1559997 : Clear 16 1559997 5 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15599995 : Clear 16 15599995 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15599997 : Clear 16 15599997 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15599999 : Clear 16 15599999 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1559999 : Clear 16 1559999 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15599995,15599997,15599999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight16_15599995
  · exact tight16_15599997
  · exact tight16_15599999

theorem tight16_155999 : Clear 16 155999 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [1559995,1559997,1559999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight16_1559995
  · exact tight16_1559997
  · exact tight16_1559999

#print axioms tight16_155999
end RecordPacking.Matrix
