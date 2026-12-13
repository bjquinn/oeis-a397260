import Scale16x27
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_159879 : Region roster16 16 159879 4 := by
  apply twig (by decide) (by decide) (by decide) [1598799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1598799

theorem stripe16_15987 : Region roster16 16 15987 3 := by
  apply twig (by decide) (by decide) (by decide) [159879] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_159879

theorem stripe16_15988 : Region roster16 16 15988 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159895 : Region roster16 16 159895 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159897 : Region roster16 16 159897 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159898 : Region roster16 16 159898 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1598995 : Region roster16 16 1598995 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1598997 : Region roster16 16 1598997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1598998 : Region roster16 16 1598998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1598999 : Region roster16 16 1598999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159899 : Region roster16 16 159899 4 := by
  apply twig (by decide) (by decide) (by decide) [1598995,1598997,1598998,1598999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe16_1598995
  · exact stripe16_1598997
  · exact stripe16_1598998
  · exact stripe16_1598999

theorem stripe16_15989 : Region roster16 16 15989 3 := by
  apply twig (by decide) (by decide) (by decide) [159895,159897,159898,159899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe16_159895
  · exact stripe16_159897
  · exact stripe16_159898
  · exact stripe16_159899

theorem stripe16_1598 : Region roster16 16 1598 2 := by
  apply twig (by decide) (by decide) (by decide) [15983,15986,15987,15988,15989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe16_15983
  · exact stripe16_15986
  · exact stripe16_15987
  · exact stripe16_15988
  · exact stripe16_15989

theorem stripe16_159915 : Region roster16 16 159915 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159917 : Region roster16 16 159917 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599195 : Region roster16 16 1599195 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599197 : Region roster16 16 1599197 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599199 : Region roster16 16 1599199 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe16_1599199
end RecordPacking.Thin
