import Scale15x1
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe15_1471 : Region roster15 15 1471 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe15_1473 : Region roster15 15 1473 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe15_1474 : Region roster15 15 1474 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe15_14759 : Region roster15 15 14759 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe15_1475 : Region roster15 15 1475 2 := by
  apply twig (by decide) (by decide) (by decide) [14759] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe15_14759

theorem stripe15_1476 : Region roster15 15 1476 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe15_14779 : Region roster15 15 14779 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe15_1477 : Region roster15 15 1477 2 := by
  apply twig (by decide) (by decide) (by decide) [14779] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe15_14779

theorem stripe15_1478 : Region roster15 15 1478 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe15_14795 : Region roster15 15 14795 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe15_1479999 : Region roster15 15 1479999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe15_147999 : Region roster15 15 147999 4 := by
  apply twig (by decide) (by decide) (by decide) [1479999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe15_1479999

theorem stripe15_14799 : Region roster15 15 14799 3 := by
  apply twig (by decide) (by decide) (by decide) [147999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe15_147999

theorem stripe15_1479 : Region roster15 15 1479 2 := by
  apply twig (by decide) (by decide) (by decide) [14795,14799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe15_14795
  · exact stripe15_14799

theorem stripe15_147 : Region roster15 15 147 1 := by
  apply twig (by decide) (by decide) (by decide) [1471,1473,1474,1475,1476,1477,1478,1479] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe15_1471
  · exact stripe15_1473
  · exact stripe15_1474
  · exact stripe15_1475
  · exact stripe15_1476
  · exact stripe15_1477
  · exact stripe15_1478
  · exact stripe15_1479

theorem stripe15_1484 : Region roster15 15 1484 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe15_1486 : Region roster15 15 1486 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe15_14879 : Region roster15 15 14879 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe15_1487 : Region roster15 15 1487 2 := by
  apply twig (by decide) (by decide) (by decide) [14879] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe15_14879

theorem stripe15_1488 : Region roster15 15 1488 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

#print axioms stripe15_1488
end RecordPacking.Thin
