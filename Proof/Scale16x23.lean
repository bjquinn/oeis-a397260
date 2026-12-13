import Scale16x22
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_1595915 : Region roster16 16 1595915 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1595919 : Region roster16 16 1595919 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159591 : Region roster16 16 159591 4 := by
  apply twig (by decide) (by decide) (by decide) [1595915,1595919] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_1595915
  · exact stripe16_1595919

theorem stripe16_1595939 : Region roster16 16 1595939 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159593 : Region roster16 16 159593 4 := by
  apply twig (by decide) (by decide) (by decide) [1595939] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1595939

theorem stripe16_159594 : Region roster16 16 159594 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1595955 : Region roster16 16 1595955 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1595957 : Region roster16 16 1595957 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1595958 : Region roster16 16 1595958 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1595959 : Region roster16 16 1595959 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159595 : Region roster16 16 159595 4 := by
  apply twig (by decide) (by decide) (by decide) [1595955,1595957,1595958,1595959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe16_1595955
  · exact stripe16_1595957
  · exact stripe16_1595958
  · exact stripe16_1595959

theorem stripe16_1595975 : Region roster16 16 1595975 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1595977 : Region roster16 16 1595977 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1595979 : Region roster16 16 1595979 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159597 : Region roster16 16 159597 4 := by
  apply twig (by decide) (by decide) (by decide) [1595975,1595977,1595979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1595975
  · exact stripe16_1595977
  · exact stripe16_1595979

theorem stripe16_1595987 : Region roster16 16 1595987 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1595989 : Region roster16 16 1595989 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe16_1595989
end RecordPacking.Thin
