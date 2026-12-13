import Scale16x23
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_159598 : Region roster16 16 159598 4 := by
  apply twig (by decide) (by decide) (by decide) [1595987,1595989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_1595987
  · exact stripe16_1595989

theorem stripe16_1595991 : Region roster16 16 1595991 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1595993 : Region roster16 16 1595993 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1595994 : Region roster16 16 1595994 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1595995 : Region roster16 16 1595995 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1595996 : Region roster16 16 1595996 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1595997 : Region roster16 16 1595997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1595998 : Region roster16 16 1595998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1595999 : Region roster16 16 1595999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159599 : Region roster16 16 159599 4 := by
  apply twig (by decide) (by decide) (by decide) [1595991,1595993,1595994,1595995,1595996,1595997,1595998,1595999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe16_1595991
  · exact stripe16_1595993
  · exact stripe16_1595994
  · exact stripe16_1595995
  · exact stripe16_1595996
  · exact stripe16_1595997
  · exact stripe16_1595998
  · exact stripe16_1595999

theorem stripe16_15959 : Region roster16 16 15959 3 := by
  apply twig (by decide) (by decide) (by decide) [159591,159593,159594,159595,159597,159598,159599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe16_159591
  · exact stripe16_159593
  · exact stripe16_159594
  · exact stripe16_159595
  · exact stripe16_159597
  · exact stripe16_159598
  · exact stripe16_159599

theorem stripe16_1595 : Region roster16 16 1595 2 := by
  apply twig (by decide) (by decide) (by decide) [15951,15953,15954,15955,15956,15957,15958,15959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe16_15951
  · exact stripe16_15953
  · exact stripe16_15954
  · exact stripe16_15955
  · exact stripe16_15956
  · exact stripe16_15957
  · exact stripe16_15958
  · exact stripe16_15959

theorem stripe16_15967 : Region roster16 16 15967 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15969 : Region roster16 16 15969 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1596 : Region roster16 16 1596 2 := by
  apply twig (by decide) (by decide) (by decide) [15967,15969] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_15967
  · exact stripe16_15969

#print axioms stripe16_1596
end RecordPacking.Thin
