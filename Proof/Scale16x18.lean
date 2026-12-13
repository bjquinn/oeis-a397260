import Scale16x17
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_1586 : Region roster16 16 1586 2 := by
  apply twig (by decide) (by decide) (by decide) [15869] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_15869

theorem stripe16_15875 : Region roster16 16 15875 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15877 : Region roster16 16 15877 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1587999 : Region roster16 16 1587999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_158799 : Region roster16 16 158799 4 := by
  apply twig (by decide) (by decide) (by decide) [1587999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1587999

theorem stripe16_15879 : Region roster16 16 15879 3 := by
  apply twig (by decide) (by decide) (by decide) [158799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_158799

theorem stripe16_1587 : Region roster16 16 1587 2 := by
  apply twig (by decide) (by decide) (by decide) [15875,15877,15879] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_15875
  · exact stripe16_15877
  · exact stripe16_15879

theorem stripe16_15887 : Region roster16 16 15887 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15889 : Region roster16 16 15889 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1588 : Region roster16 16 1588 2 := by
  apply twig (by decide) (by decide) (by decide) [15887,15889] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_15887
  · exact stripe16_15889

theorem stripe16_15895 : Region roster16 16 15895 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_158979 : Region roster16 16 158979 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15897 : Region roster16 16 15897 3 := by
  apply twig (by decide) (by decide) (by decide) [158979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_158979

theorem stripe16_15898 : Region roster16 16 15898 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_158995 : Region roster16 16 158995 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1589979 : Region roster16 16 1589979 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe16_1589979
end RecordPacking.Thin
