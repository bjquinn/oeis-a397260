import Scale16x30
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_159973 : Region roster16 16 159973 4 := by
  apply twig (by decide) (by decide) (by decide) [1599739] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1599739

theorem stripe16_1599755 : Region roster16 16 1599755 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599757 : Region roster16 16 1599757 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599759 : Region roster16 16 1599759 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159975 : Region roster16 16 159975 4 := by
  apply twig (by decide) (by decide) (by decide) [1599755,1599757,1599759] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1599755
  · exact stripe16_1599757
  · exact stripe16_1599759

theorem stripe16_1599775 : Region roster16 16 1599775 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599777 : Region roster16 16 1599777 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599779 : Region roster16 16 1599779 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159977 : Region roster16 16 159977 4 := by
  apply twig (by decide) (by decide) (by decide) [1599775,1599777,1599779] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1599775
  · exact stripe16_1599777
  · exact stripe16_1599779

theorem stripe16_1599789 : Region roster16 16 1599789 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159978 : Region roster16 16 159978 4 := by
  apply twig (by decide) (by decide) (by decide) [1599789] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1599789

theorem stripe16_1599793 : Region roster16 16 1599793 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599795 : Region roster16 16 1599795 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599797 : Region roster16 16 1599797 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599798 : Region roster16 16 1599798 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe16_1599798
end RecordPacking.Thin
