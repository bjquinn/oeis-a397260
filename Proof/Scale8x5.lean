import Scale8x4
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe8_799979 : Region roster8 8 799979 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_79997 : Region roster8 8 79997 4 := by
  apply twig (by decide) (by decide) (by decide) [799977,799978,799979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe8_799977
  · exact stripe8_799978
  · exact stripe8_799979

theorem stripe8_799987 : Region roster8 8 799987 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_799988 : Region roster8 8 799988 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_799989 : Region roster8 8 799989 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_79998 : Region roster8 8 79998 4 := by
  apply twig (by decide) (by decide) (by decide) [799987,799988,799989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe8_799987
  · exact stripe8_799988
  · exact stripe8_799989

theorem stripe8_799995 : Region roster8 8 799995 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_799996 : Region roster8 8 799996 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_799997 : Region roster8 8 799997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_799998 : Region roster8 8 799998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_799999 : Region roster8 8 799999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_79999 : Region roster8 8 79999 4 := by
  apply twig (by decide) (by decide) (by decide) [799995,799996,799997,799998,799999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe8_799995
  · exact stripe8_799996
  · exact stripe8_799997
  · exact stripe8_799998
  · exact stripe8_799999

theorem stripe8_7999 : Region roster8 8 7999 3 := by
  apply twig (by decide) (by decide) (by decide) [79995,79996,79997,79998,79999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe8_79995
  · exact stripe8_79996
  · exact stripe8_79997
  · exact stripe8_79998
  · exact stripe8_79999

theorem stripe8_799 : Region roster8 8 799 2 := by
  apply twig (by decide) (by decide) (by decide) [7995,7996,7997,7998,7999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe8_7995
  · exact stripe8_7996
  · exact stripe8_7997
  · exact stripe8_7998
  · exact stripe8_7999

theorem stripe8_79 : Region roster8 8 79 1 := by
  apply twig (by decide) (by decide) (by decide) [791,793,794,795,796,797,798,799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe8_791
  · exact stripe8_793
  · exact stripe8_794
  · exact stripe8_795
  · exact stripe8_796
  · exact stripe8_797
  · exact stripe8_798
  · exact stripe8_799

theorem stripe8_7 : Region roster8 8 7 0 := by
  apply twig (by decide) (by decide) (by decide) [70,71,72,73,74,75,76,77,78,79] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe8_70
  · exact stripe8_71
  · exact stripe8_72
  · exact stripe8_73
  · exact stripe8_74
  · exact stripe8_75
  · exact stripe8_76
  · exact stripe8_77
  · exact stripe8_78
  · exact stripe8_79

#print axioms stripe8_7
end RecordPacking.Thin
