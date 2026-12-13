import Scale16x12
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_157599 : Region roster16 16 157599 4 := by
  apply twig (by decide) (by decide) (by decide) [1575995,1575997,1575999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1575995
  · exact stripe16_1575997
  · exact stripe16_1575999

theorem stripe16_15759 : Region roster16 16 15759 3 := by
  apply twig (by decide) (by decide) (by decide) [157595,157597,157599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_157595
  · exact stripe16_157597
  · exact stripe16_157599

theorem stripe16_1575 : Region roster16 16 1575 2 := by
  apply twig (by decide) (by decide) (by decide) [15755,15757,15758,15759] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe16_15755
  · exact stripe16_15757
  · exact stripe16_15758
  · exact stripe16_15759

theorem stripe16_1576 : Region roster16 16 1576 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_15773 : Region roster16 16 15773 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1577599 : Region roster16 16 1577599 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_157759 : Region roster16 16 157759 4 := by
  apply twig (by decide) (by decide) (by decide) [1577599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1577599

theorem stripe16_15775 : Region roster16 16 15775 3 := by
  apply twig (by decide) (by decide) (by decide) [157759] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_157759

theorem stripe16_157777 : Region roster16 16 157777 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1577797 : Region roster16 16 1577797 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1577799 : Region roster16 16 1577799 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_157779 : Region roster16 16 157779 4 := by
  apply twig (by decide) (by decide) (by decide) [1577797,1577799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_1577797
  · exact stripe16_1577799

theorem stripe16_15777 : Region roster16 16 15777 3 := by
  apply twig (by decide) (by decide) (by decide) [157777,157779] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_157777
  · exact stripe16_157779

theorem stripe16_15778 : Region roster16 16 15778 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_157795 : Region roster16 16 157795 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe16_157795
end RecordPacking.Thin
