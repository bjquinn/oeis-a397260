import Scale14x0
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe14_13595 : Region roster14 14 13595 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_13597 : Region roster14 14 13597 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_135997 : Region roster14 14 135997 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_1359995 : Region roster14 14 1359995 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_1359997 : Region roster14 14 1359997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_1359999 : Region roster14 14 1359999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_135999 : Region roster14 14 135999 4 := by
  apply twig (by decide) (by decide) (by decide) [1359995,1359997,1359999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe14_1359995
  · exact stripe14_1359997
  · exact stripe14_1359999

theorem stripe14_13599 : Region roster14 14 13599 3 := by
  apply twig (by decide) (by decide) (by decide) [135997,135999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe14_135997
  · exact stripe14_135999

theorem stripe14_1359 : Region roster14 14 1359 2 := by
  apply twig (by decide) (by decide) (by decide) [13595,13597,13599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe14_13595
  · exact stripe14_13597
  · exact stripe14_13599

theorem stripe14_135 : Region roster14 14 135 1 := by
  apply twig (by decide) (by decide) (by decide) [1351,1353,1355,1356,1357,1358,1359] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe14_1351
  · exact stripe14_1353
  · exact stripe14_1355
  · exact stripe14_1356
  · exact stripe14_1357
  · exact stripe14_1358
  · exact stripe14_1359

theorem stripe14_1367 : Region roster14 14 1367 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe14_1369 : Region roster14 14 1369 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe14_136 : Region roster14 14 136 1 := by
  apply twig (by decide) (by decide) (by decide) [1367,1369] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe14_1367
  · exact stripe14_1369

theorem stripe14_1371 : Region roster14 14 1371 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe14_1373 : Region roster14 14 1373 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe14_13759 : Region roster14 14 13759 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_1375 : Region roster14 14 1375 2 := by
  apply twig (by decide) (by decide) (by decide) [13759] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe14_13759

theorem stripe14_1376 : Region roster14 14 1376 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe14_13779 : Region roster14 14 13779 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_1377 : Region roster14 14 1377 2 := by
  apply twig (by decide) (by decide) (by decide) [13779] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe14_13779

#print axioms stripe14_1377
end RecordPacking.Thin
