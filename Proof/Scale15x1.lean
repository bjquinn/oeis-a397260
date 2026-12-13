import Scale15x0
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe15_143999 : Region roster15 15 143999 4 := by
  apply twig (by decide) (by decide) (by decide) [1439996,1439998,1439999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe15_1439996
  · exact stripe15_1439998
  · exact stripe15_1439999

theorem stripe15_14399 : Region roster15 15 14399 3 := by
  apply twig (by decide) (by decide) (by decide) [143998,143999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe15_143998
  · exact stripe15_143999

theorem stripe15_1439 : Region roster15 15 1439 2 := by
  apply twig (by decide) (by decide) (by decide) [14396,14398,14399] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe15_14396
  · exact stripe15_14398
  · exact stripe15_14399

theorem stripe15_143 : Region roster15 15 143 1 := by
  apply twig (by decide) (by decide) (by decide) [1430,1433,1435,1436,1437,1438,1439] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe15_1430
  · exact stripe15_1433
  · exact stripe15_1435
  · exact stripe15_1436
  · exact stripe15_1437
  · exact stripe15_1438
  · exact stripe15_1439

theorem stripe15_144 : Region roster15 15 144 1 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe15_1455 : Region roster15 15 1455 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe15_1457 : Region roster15 15 1457 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe15_1459 : Region roster15 15 1459 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe15_145 : Region roster15 15 145 1 := by
  apply twig (by decide) (by decide) (by decide) [1455,1457,1459] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe15_1455
  · exact stripe15_1457
  · exact stripe15_1459

theorem stripe15_1463 : Region roster15 15 1463 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe15_1465 : Region roster15 15 1465 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe15_1466 : Region roster15 15 1466 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe15_1467 : Region roster15 15 1467 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe15_1468 : Region roster15 15 1468 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe15_14699 : Region roster15 15 14699 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe15_1469 : Region roster15 15 1469 2 := by
  apply twig (by decide) (by decide) (by decide) [14699] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe15_14699

theorem stripe15_146 : Region roster15 15 146 1 := by
  apply twig (by decide) (by decide) (by decide) [1463,1465,1466,1467,1468,1469] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe15_1463
  · exact stripe15_1465
  · exact stripe15_1466
  · exact stripe15_1467
  · exact stripe15_1468
  · exact stripe15_1469

#print axioms stripe15_146
end RecordPacking.Thin
