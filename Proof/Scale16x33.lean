import Scale16x32
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_1599935 : Region roster16 16 1599935 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599937 : Region roster16 16 1599937 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599939 : Region roster16 16 1599939 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159993 : Region roster16 16 159993 4 := by
  apply twig (by decide) (by decide) (by decide) [1599935,1599937,1599939] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1599935
  · exact stripe16_1599937
  · exact stripe16_1599939

theorem stripe16_1599947 : Region roster16 16 1599947 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599949 : Region roster16 16 1599949 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159994 : Region roster16 16 159994 4 := by
  apply twig (by decide) (by decide) (by decide) [1599947,1599949] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_1599947
  · exact stripe16_1599949

theorem stripe16_1599951 : Region roster16 16 1599951 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599953 : Region roster16 16 1599953 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599955 : Region roster16 16 1599955 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599957 : Region roster16 16 1599957 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599958 : Region roster16 16 1599958 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599959 : Region roster16 16 1599959 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159995 : Region roster16 16 159995 4 := by
  apply twig (by decide) (by decide) (by decide) [1599951,1599953,1599955,1599957,1599958,1599959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe16_1599951
  · exact stripe16_1599953
  · exact stripe16_1599955
  · exact stripe16_1599957
  · exact stripe16_1599958
  · exact stripe16_1599959

theorem stripe16_1599969 : Region roster16 16 1599969 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159996 : Region roster16 16 159996 4 := by
  apply twig (by decide) (by decide) (by decide) [1599969] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1599969

theorem stripe16_1599973 : Region roster16 16 1599973 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe16_1599973
end RecordPacking.Thin
