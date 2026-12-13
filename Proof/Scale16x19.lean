import Scale16x18
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_158997 : Region roster16 16 158997 4 := by
  apply twig (by decide) (by decide) (by decide) [1589979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1589979

theorem stripe16_158998 : Region roster16 16 158998 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1589995 : Region roster16 16 1589995 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1589997 : Region roster16 16 1589997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1589998 : Region roster16 16 1589998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1589999 : Region roster16 16 1589999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_158999 : Region roster16 16 158999 4 := by
  apply twig (by decide) (by decide) (by decide) [1589995,1589997,1589998,1589999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe16_1589995
  · exact stripe16_1589997
  · exact stripe16_1589998
  · exact stripe16_1589999

theorem stripe16_15899 : Region roster16 16 15899 3 := by
  apply twig (by decide) (by decide) (by decide) [158995,158997,158998,158999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe16_158995
  · exact stripe16_158997
  · exact stripe16_158998
  · exact stripe16_158999

theorem stripe16_1589 : Region roster16 16 1589 2 := by
  apply twig (by decide) (by decide) (by decide) [15895,15897,15898,15899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe16_15895
  · exact stripe16_15897
  · exact stripe16_15898
  · exact stripe16_15899

theorem stripe16_158 : Region roster16 16 158 1 := by
  apply twig (by decide) (by decide) (by decide) [1580,1581,1582,1583,1585,1586,1587,1588,1589] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe16_1580
  · exact stripe16_1581
  · exact stripe16_1582
  · exact stripe16_1583
  · exact stripe16_1585
  · exact stripe16_1586
  · exact stripe16_1587
  · exact stripe16_1588
  · exact stripe16_1589

theorem stripe16_1590 : Region roster16 16 1590 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_15911 : Region roster16 16 15911 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15915 : Region roster16 16 15915 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15917 : Region roster16 16 15917 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159195 : Region roster16 16 159195 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1591995 : Region roster16 16 1591995 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1591999 : Region roster16 16 1591999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe16_1591999
end RecordPacking.Thin
