import Scale16x6
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_15575 : Region roster16 16 15575 3 := by
  apply twig (by decide) (by decide) (by decide) [155759] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_155759

theorem stripe16_155779 : Region roster16 16 155779 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15577 : Region roster16 16 15577 3 := by
  apply twig (by decide) (by decide) (by decide) [155779] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_155779

theorem stripe16_15578 : Region roster16 16 15578 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_155795 : Region roster16 16 155795 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1557979 : Region roster16 16 1557979 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_155797 : Region roster16 16 155797 4 := by
  apply twig (by decide) (by decide) (by decide) [1557979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1557979

theorem stripe16_1557995 : Region roster16 16 1557995 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1557997 : Region roster16 16 1557997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1557999 : Region roster16 16 1557999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_155799 : Region roster16 16 155799 4 := by
  apply twig (by decide) (by decide) (by decide) [1557995,1557997,1557999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1557995
  · exact stripe16_1557997
  · exact stripe16_1557999

theorem stripe16_15579 : Region roster16 16 15579 3 := by
  apply twig (by decide) (by decide) (by decide) [155795,155797,155799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_155795
  · exact stripe16_155797
  · exact stripe16_155799

theorem stripe16_1557 : Region roster16 16 1557 2 := by
  apply twig (by decide) (by decide) (by decide) [15573,15575,15577,15578,15579] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe16_15573
  · exact stripe16_15575
  · exact stripe16_15577
  · exact stripe16_15578
  · exact stripe16_15579

theorem stripe16_15587 : Region roster16 16 15587 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15589 : Region roster16 16 15589 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1558 : Region roster16 16 1558 2 := by
  apply twig (by decide) (by decide) (by decide) [15587,15589] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_15587
  · exact stripe16_15589

#print axioms stripe16_1558
end RecordPacking.Thin
