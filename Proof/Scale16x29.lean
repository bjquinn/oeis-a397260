import Scale16x28
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_159919 : Region roster16 16 159919 4 := by
  apply twig (by decide) (by decide) (by decide) [1599195,1599197,1599199] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1599195
  · exact stripe16_1599197
  · exact stripe16_1599199

theorem stripe16_15991 : Region roster16 16 15991 3 := by
  apply twig (by decide) (by decide) (by decide) [159915,159917,159919] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_159915
  · exact stripe16_159917
  · exact stripe16_159919

theorem stripe16_159935 : Region roster16 16 159935 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159937 : Region roster16 16 159937 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599397 : Region roster16 16 1599397 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599399 : Region roster16 16 1599399 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159939 : Region roster16 16 159939 4 := by
  apply twig (by decide) (by decide) (by decide) [1599397,1599399] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_1599397
  · exact stripe16_1599399

theorem stripe16_15993 : Region roster16 16 15993 3 := by
  apply twig (by decide) (by decide) (by decide) [159935,159937,159939] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_159935
  · exact stripe16_159937
  · exact stripe16_159939

theorem stripe16_159947 : Region roster16 16 159947 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15994 : Region roster16 16 15994 3 := by
  apply twig (by decide) (by decide) (by decide) [159947] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_159947

theorem stripe16_159951 : Region roster16 16 159951 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159953 : Region roster16 16 159953 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599555 : Region roster16 16 1599555 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599557 : Region roster16 16 1599557 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599559 : Region roster16 16 1599559 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159955 : Region roster16 16 159955 4 := by
  apply twig (by decide) (by decide) (by decide) [1599555,1599557,1599559] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1599555
  · exact stripe16_1599557
  · exact stripe16_1599559

theorem stripe16_1599575 : Region roster16 16 1599575 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599577 : Region roster16 16 1599577 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe16_1599577
end RecordPacking.Thin
