import Scale16x16
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_157999 : Region roster16 16 157999 4 := by
  apply twig (by decide) (by decide) (by decide) [1579993,1579995,1579997,1579998,1579999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe16_1579993
  · exact stripe16_1579995
  · exact stripe16_1579997
  · exact stripe16_1579998
  · exact stripe16_1579999

theorem stripe16_15799 : Region roster16 16 15799 3 := by
  apply twig (by decide) (by decide) (by decide) [157993,157995,157997,157998,157999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe16_157993
  · exact stripe16_157995
  · exact stripe16_157997
  · exact stripe16_157998
  · exact stripe16_157999

theorem stripe16_1579 : Region roster16 16 1579 2 := by
  apply twig (by decide) (by decide) (by decide) [15791,15793,15795,15797,15798,15799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe16_15791
  · exact stripe16_15793
  · exact stripe16_15795
  · exact stripe16_15797
  · exact stripe16_15798
  · exact stripe16_15799

theorem stripe16_157 : Region roster16 16 157 1 := by
  apply twig (by decide) (by decide) (by decide) [1571,1572,1573,1574,1575,1576,1577,1578,1579] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe16_1571
  · exact stripe16_1572
  · exact stripe16_1573
  · exact stripe16_1574
  · exact stripe16_1575
  · exact stripe16_1576
  · exact stripe16_1577
  · exact stripe16_1578
  · exact stripe16_1579

theorem stripe16_1580 : Region roster16 16 1580 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_1581 : Region roster16 16 1581 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_1582 : Region roster16 16 1582 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_15838 : Region roster16 16 15838 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1583998 : Region roster16 16 1583998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1583999 : Region roster16 16 1583999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_158399 : Region roster16 16 158399 4 := by
  apply twig (by decide) (by decide) (by decide) [1583998,1583999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_1583998
  · exact stripe16_1583999

theorem stripe16_15839 : Region roster16 16 15839 3 := by
  apply twig (by decide) (by decide) (by decide) [158399] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_158399

theorem stripe16_1583 : Region roster16 16 1583 2 := by
  apply twig (by decide) (by decide) (by decide) [15838,15839] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_15838
  · exact stripe16_15839

theorem stripe16_1585 : Region roster16 16 1585 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_15869 : Region roster16 16 15869 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe16_15869
end RecordPacking.Thin
