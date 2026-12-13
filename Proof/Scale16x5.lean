import Scale16x4
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_1550 : Region roster16 16 1550 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_15515 : Region roster16 16 15515 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_155199 : Region roster16 16 155199 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15519 : Region roster16 16 15519 3 := by
  apply twig (by decide) (by decide) (by decide) [155199] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_155199

theorem stripe16_1551 : Region roster16 16 1551 2 := by
  apply twig (by decide) (by decide) (by decide) [15515,15519] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_15515
  · exact stripe16_15519

theorem stripe16_1552 : Region roster16 16 1552 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_15537 : Region roster16 16 15537 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1553999 : Region roster16 16 1553999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_155399 : Region roster16 16 155399 4 := by
  apply twig (by decide) (by decide) (by decide) [1553999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1553999

theorem stripe16_15539 : Region roster16 16 15539 3 := by
  apply twig (by decide) (by decide) (by decide) [155399] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_155399

theorem stripe16_1553 : Region roster16 16 1553 2 := by
  apply twig (by decide) (by decide) (by decide) [15537,15539] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_15537
  · exact stripe16_15539

theorem stripe16_1554 : Region roster16 16 1554 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_15551 : Region roster16 16 15551 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1555599 : Region roster16 16 1555599 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_155559 : Region roster16 16 155559 4 := by
  apply twig (by decide) (by decide) (by decide) [1555599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1555599

#print axioms stripe16_155559
end RecordPacking.Thin
