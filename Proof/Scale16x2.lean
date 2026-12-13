import Scale16x1
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_1519997 : Region roster16 16 1519997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1519999 : Region roster16 16 1519999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_151999 : Region roster16 16 151999 4 := by
  apply twig (by decide) (by decide) (by decide) [1519995,1519997,1519999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1519995
  · exact stripe16_1519997
  · exact stripe16_1519999

theorem stripe16_15199 : Region roster16 16 15199 3 := by
  apply twig (by decide) (by decide) (by decide) [151995,151997,151999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_151995
  · exact stripe16_151997
  · exact stripe16_151999

theorem stripe16_1519 : Region roster16 16 1519 2 := by
  apply twig (by decide) (by decide) (by decide) [15191,15195,15197,15198,15199] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe16_15191
  · exact stripe16_15195
  · exact stripe16_15197
  · exact stripe16_15198
  · exact stripe16_15199

theorem stripe16_151 : Region roster16 16 151 1 := by
  apply twig (by decide) (by decide) (by decide) [1510,1511,1513,1514,1515,1516,1517,1518,1519] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe16_1510
  · exact stripe16_1511
  · exact stripe16_1513
  · exact stripe16_1514
  · exact stripe16_1515
  · exact stripe16_1516
  · exact stripe16_1517
  · exact stripe16_1518
  · exact stripe16_1519

theorem stripe16_1526 : Region roster16 16 1526 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_1527 : Region roster16 16 1527 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_1528 : Region roster16 16 1528 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_15299 : Region roster16 16 15299 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1529 : Region roster16 16 1529 2 := by
  apply twig (by decide) (by decide) (by decide) [15299] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_15299

theorem stripe16_152 : Region roster16 16 152 1 := by
  apply twig (by decide) (by decide) (by decide) [1526,1527,1528,1529] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe16_1526
  · exact stripe16_1527
  · exact stripe16_1528
  · exact stripe16_1529

theorem stripe16_1531 : Region roster16 16 1531 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_1532 : Region roster16 16 1532 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_1533 : Region roster16 16 1533 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_1534 : Region roster16 16 1534 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

#print axioms stripe16_1534
end RecordPacking.Thin
