import Scale16x21
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_159559 : Region roster16 16 159559 4 := by
  apply twig (by decide) (by decide) (by decide) [1595595,1595597,1595599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1595595
  · exact stripe16_1595597
  · exact stripe16_1595599

theorem stripe16_15955 : Region roster16 16 15955 3 := by
  apply twig (by decide) (by decide) (by decide) [159555,159557,159559] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_159555
  · exact stripe16_159557
  · exact stripe16_159559

theorem stripe16_15956 : Region roster16 16 15956 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1595759 : Region roster16 16 1595759 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159575 : Region roster16 16 159575 4 := by
  apply twig (by decide) (by decide) (by decide) [1595759] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1595759

theorem stripe16_1595779 : Region roster16 16 1595779 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159577 : Region roster16 16 159577 4 := by
  apply twig (by decide) (by decide) (by decide) [1595779] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1595779

theorem stripe16_1595795 : Region roster16 16 1595795 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1595797 : Region roster16 16 1595797 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1595799 : Region roster16 16 1595799 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159579 : Region roster16 16 159579 4 := by
  apply twig (by decide) (by decide) (by decide) [1595795,1595797,1595799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1595795
  · exact stripe16_1595797
  · exact stripe16_1595799

theorem stripe16_15957 : Region roster16 16 15957 3 := by
  apply twig (by decide) (by decide) (by decide) [159575,159577,159579] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_159575
  · exact stripe16_159577
  · exact stripe16_159579

theorem stripe16_159587 : Region roster16 16 159587 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159589 : Region roster16 16 159589 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15958 : Region roster16 16 15958 3 := by
  apply twig (by decide) (by decide) (by decide) [159587,159589] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_159587
  · exact stripe16_159589

#print axioms stripe16_15958
end RecordPacking.Thin
