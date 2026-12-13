import Scale16x5
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_15555 : Region roster16 16 15555 3 := by
  apply twig (by decide) (by decide) (by decide) [155559] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_155559

theorem stripe16_15557 : Region roster16 16 15557 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15558 : Region roster16 16 15558 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1555959 : Region roster16 16 1555959 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_155595 : Region roster16 16 155595 4 := by
  apply twig (by decide) (by decide) (by decide) [1555959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1555959

theorem stripe16_155597 : Region roster16 16 155597 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1555995 : Region roster16 16 1555995 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1555997 : Region roster16 16 1555997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1555999 : Region roster16 16 1555999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_155599 : Region roster16 16 155599 4 := by
  apply twig (by decide) (by decide) (by decide) [1555995,1555997,1555999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1555995
  · exact stripe16_1555997
  · exact stripe16_1555999

theorem stripe16_15559 : Region roster16 16 15559 3 := by
  apply twig (by decide) (by decide) (by decide) [155595,155597,155599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_155595
  · exact stripe16_155597
  · exact stripe16_155599

theorem stripe16_1555 : Region roster16 16 1555 2 := by
  apply twig (by decide) (by decide) (by decide) [15551,15555,15557,15558,15559] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe16_15551
  · exact stripe16_15555
  · exact stripe16_15557
  · exact stripe16_15558
  · exact stripe16_15559

theorem stripe16_1556 : Region roster16 16 1556 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_15573 : Region roster16 16 15573 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1557599 : Region roster16 16 1557599 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_155759 : Region roster16 16 155759 4 := by
  apply twig (by decide) (by decide) (by decide) [1557599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1557599

#print axioms stripe16_155759
end RecordPacking.Thin
