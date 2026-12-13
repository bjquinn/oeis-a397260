import Scale16x15
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_157993 : Region roster16 16 157993 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1579955 : Region roster16 16 1579955 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1579957 : Region roster16 16 1579957 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1579959 : Region roster16 16 1579959 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_157995 : Region roster16 16 157995 4 := by
  apply twig (by decide) (by decide) (by decide) [1579955,1579957,1579959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1579955
  · exact stripe16_1579957
  · exact stripe16_1579959

theorem stripe16_1579975 : Region roster16 16 1579975 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1579977 : Region roster16 16 1579977 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1579979 : Region roster16 16 1579979 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_157997 : Region roster16 16 157997 4 := by
  apply twig (by decide) (by decide) (by decide) [1579975,1579977,1579979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1579975
  · exact stripe16_1579977
  · exact stripe16_1579979

theorem stripe16_1579989 : Region roster16 16 1579989 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_157998 : Region roster16 16 157998 4 := by
  apply twig (by decide) (by decide) (by decide) [1579989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1579989

theorem stripe16_1579993 : Region roster16 16 1579993 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1579995 : Region roster16 16 1579995 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1579997 : Region roster16 16 1579997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1579998 : Region roster16 16 1579998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1579999 : Region roster16 16 1579999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe16_1579999
end RecordPacking.Thin
