import Scale16x7
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_15591 : Region roster16 16 15591 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1559399 : Region roster16 16 1559399 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_155939 : Region roster16 16 155939 4 := by
  apply twig (by decide) (by decide) (by decide) [1559399] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1559399

theorem stripe16_15593 : Region roster16 16 15593 3 := by
  apply twig (by decide) (by decide) (by decide) [155939] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_155939

theorem stripe16_15594 : Region roster16 16 15594 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1559559 : Region roster16 16 1559559 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_155955 : Region roster16 16 155955 4 := by
  apply twig (by decide) (by decide) (by decide) [1559559] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1559559

theorem stripe16_155957 : Region roster16 16 155957 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1559595 : Region roster16 16 1559595 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1559597 : Region roster16 16 1559597 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1559599 : Region roster16 16 1559599 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_155959 : Region roster16 16 155959 4 := by
  apply twig (by decide) (by decide) (by decide) [1559595,1559597,1559599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1559595
  · exact stripe16_1559597
  · exact stripe16_1559599

theorem stripe16_15595 : Region roster16 16 15595 3 := by
  apply twig (by decide) (by decide) (by decide) [155955,155957,155959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_155955
  · exact stripe16_155957
  · exact stripe16_155959

theorem stripe16_15596 : Region roster16 16 15596 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1559759 : Region roster16 16 1559759 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe16_1559759
end RecordPacking.Thin
