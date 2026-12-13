import Scale16x2
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_15355 : Region roster16 16 15355 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15357 : Region roster16 16 15357 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1535999 : Region roster16 16 1535999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_153599 : Region roster16 16 153599 4 := by
  apply twig (by decide) (by decide) (by decide) [1535999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1535999

theorem stripe16_15359 : Region roster16 16 15359 3 := by
  apply twig (by decide) (by decide) (by decide) [153599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_153599

theorem stripe16_1535 : Region roster16 16 1535 2 := by
  apply twig (by decide) (by decide) (by decide) [15355,15357,15359] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_15355
  · exact stripe16_15357
  · exact stripe16_15359

theorem stripe16_1536 : Region roster16 16 1536 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_15377 : Region roster16 16 15377 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15379 : Region roster16 16 15379 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1537 : Region roster16 16 1537 2 := by
  apply twig (by decide) (by decide) (by decide) [15377,15379] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_15377
  · exact stripe16_15379

theorem stripe16_1538 : Region roster16 16 1538 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_15395 : Region roster16 16 15395 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15397 : Region roster16 16 15397 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_153995 : Region roster16 16 153995 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_153997 : Region roster16 16 153997 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1539995 : Region roster16 16 1539995 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1539997 : Region roster16 16 1539997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe16_1539997
end RecordPacking.Thin
