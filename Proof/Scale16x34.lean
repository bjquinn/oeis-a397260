import Scale16x33
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_1599975 : Region roster16 16 1599975 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599977 : Region roster16 16 1599977 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599978 : Region roster16 16 1599978 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599979 : Region roster16 16 1599979 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159997 : Region roster16 16 159997 4 := by
  apply twig (by decide) (by decide) (by decide) [1599973,1599975,1599977,1599978,1599979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe16_1599973
  · exact stripe16_1599975
  · exact stripe16_1599977
  · exact stripe16_1599978
  · exact stripe16_1599979

theorem stripe16_1599987 : Region roster16 16 1599987 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599988 : Region roster16 16 1599988 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599989 : Region roster16 16 1599989 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159998 : Region roster16 16 159998 4 := by
  apply twig (by decide) (by decide) (by decide) [1599987,1599988,1599989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1599987
  · exact stripe16_1599988
  · exact stripe16_1599989

theorem stripe16_1599991 : Region roster16 16 1599991 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599993 : Region roster16 16 1599993 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599994 : Region roster16 16 1599994 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599995 : Region roster16 16 1599995 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599996 : Region roster16 16 1599996 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe16_1599996
end RecordPacking.Thin
