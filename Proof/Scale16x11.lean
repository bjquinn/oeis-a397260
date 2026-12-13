import Scale16x10
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_1559996 : Region roster16 16 1559996 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1559997 : Region roster16 16 1559997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1559998 : Region roster16 16 1559998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1559999 : Region roster16 16 1559999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_155999 : Region roster16 16 155999 4 := by
  apply twig (by decide) (by decide) (by decide) [1559991,1559993,1559994,1559995,1559996,1559997,1559998,1559999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe16_1559991
  · exact stripe16_1559993
  · exact stripe16_1559994
  · exact stripe16_1559995
  · exact stripe16_1559996
  · exact stripe16_1559997
  · exact stripe16_1559998
  · exact stripe16_1559999

theorem stripe16_15599 : Region roster16 16 15599 3 := by
  apply twig (by decide) (by decide) (by decide) [155991,155993,155994,155995,155997,155998,155999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe16_155991
  · exact stripe16_155993
  · exact stripe16_155994
  · exact stripe16_155995
  · exact stripe16_155997
  · exact stripe16_155998
  · exact stripe16_155999

theorem stripe16_1559 : Region roster16 16 1559 2 := by
  apply twig (by decide) (by decide) (by decide) [15591,15593,15594,15595,15596,15597,15598,15599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe16_15591
  · exact stripe16_15593
  · exact stripe16_15594
  · exact stripe16_15595
  · exact stripe16_15596
  · exact stripe16_15597
  · exact stripe16_15598
  · exact stripe16_15599

theorem stripe16_155 : Region roster16 16 155 1 := by
  apply twig (by decide) (by decide) (by decide) [1550,1551,1552,1553,1554,1555,1556,1557,1558,1559] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe16_1550
  · exact stripe16_1551
  · exact stripe16_1552
  · exact stripe16_1553
  · exact stripe16_1554
  · exact stripe16_1555
  · exact stripe16_1556
  · exact stripe16_1557
  · exact stripe16_1558
  · exact stripe16_1559

theorem stripe16_1564 : Region roster16 16 1564 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_1565 : Region roster16 16 1565 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_1566 : Region roster16 16 1566 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_15679 : Region roster16 16 15679 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1567 : Region roster16 16 1567 2 := by
  apply twig (by decide) (by decide) (by decide) [15679] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_15679

theorem stripe16_1568 : Region roster16 16 1568 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_15699 : Region roster16 16 15699 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1569 : Region roster16 16 1569 2 := by
  apply twig (by decide) (by decide) (by decide) [15699] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_15699

#print axioms stripe16_1569
end RecordPacking.Thin
