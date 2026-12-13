import Scale14x3
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe14_139979 : Region roster14 14 139979 4 := by
  apply twig (by decide) (by decide) (by decide) [1399799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe14_1399799

theorem stripe14_13997 : Region roster14 14 13997 3 := by
  apply twig (by decide) (by decide) (by decide) [139977,139979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe14_139977
  · exact stripe14_139979

theorem stripe14_13998 : Region roster14 14 13998 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_1399959 : Region roster14 14 1399959 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_139995 : Region roster14 14 139995 4 := by
  apply twig (by decide) (by decide) (by decide) [1399959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe14_1399959

theorem stripe14_1399977 : Region roster14 14 1399977 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_1399979 : Region roster14 14 1399979 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_139997 : Region roster14 14 139997 4 := by
  apply twig (by decide) (by decide) (by decide) [1399977,1399979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe14_1399977
  · exact stripe14_1399979

theorem stripe14_139998 : Region roster14 14 139998 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_1399995 : Region roster14 14 1399995 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_1399997 : Region roster14 14 1399997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_1399998 : Region roster14 14 1399998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_1399999 : Region roster14 14 1399999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_139999 : Region roster14 14 139999 4 := by
  apply twig (by decide) (by decide) (by decide) [1399995,1399997,1399998,1399999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe14_1399995
  · exact stripe14_1399997
  · exact stripe14_1399998
  · exact stripe14_1399999

theorem stripe14_13999 : Region roster14 14 13999 3 := by
  apply twig (by decide) (by decide) (by decide) [139995,139997,139998,139999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe14_139995
  · exact stripe14_139997
  · exact stripe14_139998
  · exact stripe14_139999

theorem stripe14_1399 : Region roster14 14 1399 2 := by
  apply twig (by decide) (by decide) (by decide) [13995,13997,13998,13999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe14_13995
  · exact stripe14_13997
  · exact stripe14_13998
  · exact stripe14_13999

#print axioms stripe14_1399
end RecordPacking.Thin
