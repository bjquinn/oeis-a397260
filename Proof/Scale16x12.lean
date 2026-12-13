import Scale16x11
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_156 : Region roster16 16 156 1 := by
  apply twig (by decide) (by decide) (by decide) [1564,1565,1566,1567,1568,1569] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe16_1564
  · exact stripe16_1565
  · exact stripe16_1566
  · exact stripe16_1567
  · exact stripe16_1568
  · exact stripe16_1569

theorem stripe16_15719 : Region roster16 16 15719 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1571 : Region roster16 16 1571 2 := by
  apply twig (by decide) (by decide) (by decide) [15719] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_15719

theorem stripe16_1572 : Region roster16 16 1572 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_15739 : Region roster16 16 15739 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1573 : Region roster16 16 1573 2 := by
  apply twig (by decide) (by decide) (by decide) [15739] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_15739

theorem stripe16_1574 : Region roster16 16 1574 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_15755 : Region roster16 16 15755 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_157579 : Region roster16 16 157579 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15757 : Region roster16 16 15757 3 := by
  apply twig (by decide) (by decide) (by decide) [157579] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_157579

theorem stripe16_15758 : Region roster16 16 15758 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_157595 : Region roster16 16 157595 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1575979 : Region roster16 16 1575979 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_157597 : Region roster16 16 157597 4 := by
  apply twig (by decide) (by decide) (by decide) [1575979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1575979

theorem stripe16_1575995 : Region roster16 16 1575995 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1575997 : Region roster16 16 1575997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1575999 : Region roster16 16 1575999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe16_1575999
end RecordPacking.Thin
