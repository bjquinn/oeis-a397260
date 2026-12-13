import Scale16x34
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_1599997 : Region roster16 16 1599997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599998 : Region roster16 16 1599998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599999 : Region roster16 16 1599999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159999 : Region roster16 16 159999 4 := by
  apply twig (by decide) (by decide) (by decide) [1599991,1599993,1599994,1599995,1599996,1599997,1599998,1599999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe16_1599991
  · exact stripe16_1599993
  · exact stripe16_1599994
  · exact stripe16_1599995
  · exact stripe16_1599996
  · exact stripe16_1599997
  · exact stripe16_1599998
  · exact stripe16_1599999

theorem stripe16_15999 : Region roster16 16 15999 3 := by
  apply twig (by decide) (by decide) (by decide) [159991,159993,159994,159995,159996,159997,159998,159999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe16_159991
  · exact stripe16_159993
  · exact stripe16_159994
  · exact stripe16_159995
  · exact stripe16_159996
  · exact stripe16_159997
  · exact stripe16_159998
  · exact stripe16_159999

theorem stripe16_1599 : Region roster16 16 1599 2 := by
  apply twig (by decide) (by decide) (by decide) [15991,15993,15994,15995,15996,15997,15998,15999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe16_15991
  · exact stripe16_15993
  · exact stripe16_15994
  · exact stripe16_15995
  · exact stripe16_15996
  · exact stripe16_15997
  · exact stripe16_15998
  · exact stripe16_15999

theorem stripe16_159 : Region roster16 16 159 1 := by
  apply twig (by decide) (by decide) (by decide) [1590,1591,1592,1593,1594,1595,1596,1597,1598,1599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe16_1590
  · exact stripe16_1591
  · exact stripe16_1592
  · exact stripe16_1593
  · exact stripe16_1594
  · exact stripe16_1595
  · exact stripe16_1596
  · exact stripe16_1597
  · exact stripe16_1598
  · exact stripe16_1599

theorem stripe16_15 : Region roster16 16 15 0 := by
  apply twig (by decide) (by decide) (by decide) [150,151,152,153,154,155,156,157,158,159] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe16_150
  · exact stripe16_151
  · exact stripe16_152
  · exact stripe16_153
  · exact stripe16_154
  · exact stripe16_155
  · exact stripe16_156
  · exact stripe16_157
  · exact stripe16_158
  · exact stripe16_159

#print axioms stripe16_15
end RecordPacking.Thin
