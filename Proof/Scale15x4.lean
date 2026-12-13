import Scale15x3
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe15_14997 : Region roster15 15 14997 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe15_149987 : Region roster15 15 149987 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe15_14998 : Region roster15 15 14998 3 := by
  apply twig (by decide) (by decide) (by decide) [149987] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe15_149987

theorem stripe15_149993 : Region roster15 15 149993 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe15_149996 : Region roster15 15 149996 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe15_149997 : Region roster15 15 149997 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe15_149998 : Region roster15 15 149998 4 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe15_1499995 : Region roster15 15 1499995 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe15_1499996 : Region roster15 15 1499996 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe15_1499997 : Region roster15 15 1499997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe15_1499998 : Region roster15 15 1499998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe15_1499999 : Region roster15 15 1499999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe15_149999 : Region roster15 15 149999 4 := by
  apply twig (by decide) (by decide) (by decide) [1499995,1499996,1499997,1499998,1499999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe15_1499995
  · exact stripe15_1499996
  · exact stripe15_1499997
  · exact stripe15_1499998
  · exact stripe15_1499999

theorem stripe15_14999 : Region roster15 15 14999 3 := by
  apply twig (by decide) (by decide) (by decide) [149993,149996,149997,149998,149999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe15_149993
  · exact stripe15_149996
  · exact stripe15_149997
  · exact stripe15_149998
  · exact stripe15_149999

theorem stripe15_1499 : Region roster15 15 1499 2 := by
  apply twig (by decide) (by decide) (by decide) [14993,14995,14996,14997,14998,14999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe15_14993
  · exact stripe15_14995
  · exact stripe15_14996
  · exact stripe15_14997
  · exact stripe15_14998
  · exact stripe15_14999

theorem stripe15_149 : Region roster15 15 149 1 := by
  apply twig (by decide) (by decide) (by decide) [1490,1491,1492,1493,1494,1495,1496,1497,1498,1499] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe15_1490
  · exact stripe15_1491
  · exact stripe15_1492
  · exact stripe15_1493
  · exact stripe15_1494
  · exact stripe15_1495
  · exact stripe15_1496
  · exact stripe15_1497
  · exact stripe15_1498
  · exact stripe15_1499

theorem stripe15_14 : Region roster15 15 14 0 := by
  apply twig (by decide) (by decide) (by decide) [140,141,142,143,144,145,146,147,148,149] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe15_140
  · exact stripe15_141
  · exact stripe15_142
  · exact stripe15_143
  · exact stripe15_144
  · exact stripe15_145
  · exact stripe15_146
  · exact stripe15_147
  · exact stripe15_148
  · exact stripe15_149

#print axioms stripe15_14
end RecordPacking.Thin
