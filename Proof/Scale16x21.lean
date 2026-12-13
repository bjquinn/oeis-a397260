import Scale16x20
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_1593 : Region roster16 16 1593 2 := by
  apply twig (by decide) (by decide) (by decide) [15935,15937,15939] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_15935
  · exact stripe16_15937
  · exact stripe16_15939

theorem stripe16_15947 : Region roster16 16 15947 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15949 : Region roster16 16 15949 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1594 : Region roster16 16 1594 2 := by
  apply twig (by decide) (by decide) (by decide) [15947,15949] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_15947
  · exact stripe16_15949

theorem stripe16_159515 : Region roster16 16 159515 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159519 : Region roster16 16 159519 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15951 : Region roster16 16 15951 3 := by
  apply twig (by decide) (by decide) (by decide) [159515,159519] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_159515
  · exact stripe16_159519

theorem stripe16_15953 : Region roster16 16 15953 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15954 : Region roster16 16 15954 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1595559 : Region roster16 16 1595559 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159555 : Region roster16 16 159555 4 := by
  apply twig (by decide) (by decide) (by decide) [1595559] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1595559

theorem stripe16_1595579 : Region roster16 16 1595579 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159557 : Region roster16 16 159557 4 := by
  apply twig (by decide) (by decide) (by decide) [1595579] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1595579

theorem stripe16_1595595 : Region roster16 16 1595595 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1595597 : Region roster16 16 1595597 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1595599 : Region roster16 16 1595599 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe16_1595599
end RecordPacking.Thin
