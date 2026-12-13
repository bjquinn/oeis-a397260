import Ord16x25
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight16_15999997 : Clear 16 15999997 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15999998 : Clear 16 15999998 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_15999999 : Clear 16 15999999 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight16_1599999 : Clear 16 1599999 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15999995,15999997,15999998,15999999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact tight16_15999995
  · exact tight16_15999997
  · exact tight16_15999998
  · exact tight16_15999999

theorem tight16_159999 : Clear 16 159999 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [1599995,1599997,1599998,1599999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact tight16_1599995
  · exact tight16_1599997
  · exact tight16_1599998
  · exact tight16_1599999

theorem tight16_15999 : Clear 16 15999 3 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [159991,159993,159995,159997,159998,159999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact tight16_159991
  · exact tight16_159993
  · exact tight16_159995
  · exact tight16_159997
  · exact tight16_159998
  · exact tight16_159999

theorem tight16_1599 : Clear 16 1599 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [15991,15993,15994,15995,15996,15997,15998,15999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tight16_15991
  · exact tight16_15993
  · exact tight16_15994
  · exact tight16_15995
  · exact tight16_15996
  · exact tight16_15997
  · exact tight16_15998
  · exact tight16_15999

theorem tight16_159 : Clear 16 159 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [1590,1591,1592,1593,1594,1595,1596,1597,1598,1599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tight16_1590
  · exact tight16_1591
  · exact tight16_1592
  · exact tight16_1593
  · exact tight16_1594
  · exact tight16_1595
  · exact tight16_1596
  · exact tight16_1597
  · exact tight16_1598
  · exact tight16_1599

theorem tight16_15 : Clear 16 15 0 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [150,151,152,153,154,155,156,157,158,159] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tight16_150
  · exact tight16_151
  · exact tight16_152
  · exact tight16_153
  · exact tight16_154
  · exact tight16_155
  · exact tight16_156
  · exact tight16_157
  · exact tight16_158
  · exact tight16_159

theorem ordinary16 : Link.Row 16 := full_row tight16_15
#print axioms ordinary16
end RecordPacking.Matrix
