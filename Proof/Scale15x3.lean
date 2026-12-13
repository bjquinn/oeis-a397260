import Scale15x2
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe15_1489 : Region roster15 15 1489 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe15_148 : Region roster15 15 148 1 := by
  apply twig (by decide) (by decide) (by decide) [1484,1486,1487,1488,1489] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe15_1484
  · exact stripe15_1486
  · exact stripe15_1487
  · exact stripe15_1488
  · exact stripe15_1489

theorem stripe15_1490 : Region roster15 15 1490 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe15_1491 : Region roster15 15 1491 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe15_1492 : Region roster15 15 1492 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe15_14939 : Region roster15 15 14939 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe15_1493 : Region roster15 15 1493 2 := by
  apply twig (by decide) (by decide) (by decide) [14939] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe15_14939

theorem stripe15_1494 : Region roster15 15 1494 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe15_14959 : Region roster15 15 14959 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe15_1495 : Region roster15 15 1495 2 := by
  apply twig (by decide) (by decide) (by decide) [14959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe15_14959

theorem stripe15_14969 : Region roster15 15 14969 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe15_1496 : Region roster15 15 1496 2 := by
  apply twig (by decide) (by decide) (by decide) [14969] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe15_14969

theorem stripe15_14979 : Region roster15 15 14979 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe15_1497 : Region roster15 15 1497 2 := by
  apply twig (by decide) (by decide) (by decide) [14979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe15_14979

theorem stripe15_14987 : Region roster15 15 14987 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe15_14989 : Region roster15 15 14989 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe15_1498 : Region roster15 15 1498 2 := by
  apply twig (by decide) (by decide) (by decide) [14987,14989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe15_14987
  · exact stripe15_14989

theorem stripe15_14993 : Region roster15 15 14993 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe15_14995 : Region roster15 15 14995 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe15_14996 : Region roster15 15 14996 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe15_14996
end RecordPacking.Thin
