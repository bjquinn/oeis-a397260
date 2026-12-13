import Scale16x29
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_1599579 : Region roster16 16 1599579 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159957 : Region roster16 16 159957 4 := by
  apply twig (by decide) (by decide) (by decide) [1599575,1599577,1599579] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1599575
  · exact stripe16_1599577
  · exact stripe16_1599579

theorem stripe16_1599587 : Region roster16 16 1599587 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599589 : Region roster16 16 1599589 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159958 : Region roster16 16 159958 4 := by
  apply twig (by decide) (by decide) (by decide) [1599587,1599589] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_1599587
  · exact stripe16_1599589

theorem stripe16_1599591 : Region roster16 16 1599591 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599593 : Region roster16 16 1599593 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599595 : Region roster16 16 1599595 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599597 : Region roster16 16 1599597 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599598 : Region roster16 16 1599598 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599599 : Region roster16 16 1599599 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159959 : Region roster16 16 159959 4 := by
  apply twig (by decide) (by decide) (by decide) [1599591,1599593,1599595,1599597,1599598,1599599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe16_1599591
  · exact stripe16_1599593
  · exact stripe16_1599595
  · exact stripe16_1599597
  · exact stripe16_1599598
  · exact stripe16_1599599

theorem stripe16_15995 : Region roster16 16 15995 3 := by
  apply twig (by decide) (by decide) (by decide) [159951,159953,159955,159957,159958,159959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe16_159951
  · exact stripe16_159953
  · exact stripe16_159955
  · exact stripe16_159957
  · exact stripe16_159958
  · exact stripe16_159959

theorem stripe16_159969 : Region roster16 16 159969 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15996 : Region roster16 16 15996 3 := by
  apply twig (by decide) (by decide) (by decide) [159969] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_159969

theorem stripe16_1599739 : Region roster16 16 1599739 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe16_1599739
end RecordPacking.Thin
