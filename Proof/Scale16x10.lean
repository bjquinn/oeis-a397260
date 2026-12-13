import Scale16x9
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_155994 : Region roster16 16 155994 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1559955 : Region roster16 16 1559955 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1559957 : Region roster16 16 1559957 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1559959 : Region roster16 16 1559959 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_155995 : Region roster16 16 155995 4 := by
  apply twig (by decide) (by decide) (by decide) [1559955,1559957,1559959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1559955
  · exact stripe16_1559957
  · exact stripe16_1559959

theorem stripe16_1559975 : Region roster16 16 1559975 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1559977 : Region roster16 16 1559977 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1559979 : Region roster16 16 1559979 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_155997 : Region roster16 16 155997 4 := by
  apply twig (by decide) (by decide) (by decide) [1559975,1559977,1559979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1559975
  · exact stripe16_1559977
  · exact stripe16_1559979

theorem stripe16_1559987 : Region roster16 16 1559987 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1559989 : Region roster16 16 1559989 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_155998 : Region roster16 16 155998 4 := by
  apply twig (by decide) (by decide) (by decide) [1559987,1559989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_1559987
  · exact stripe16_1559989

theorem stripe16_1559991 : Region roster16 16 1559991 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1559993 : Region roster16 16 1559993 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1559994 : Region roster16 16 1559994 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1559995 : Region roster16 16 1559995 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe16_1559995
end RecordPacking.Thin
