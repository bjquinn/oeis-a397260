import Scale14x2
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe14_13957 : Region roster14 14 13957 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_1395999 : Region roster14 14 1395999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_139599 : Region roster14 14 139599 4 := by
  apply twig (by decide) (by decide) (by decide) [1395999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe14_1395999

theorem stripe14_13959 : Region roster14 14 13959 3 := by
  apply twig (by decide) (by decide) (by decide) [139599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe14_139599

theorem stripe14_1395 : Region roster14 14 1395 2 := by
  apply twig (by decide) (by decide) (by decide) [13957,13959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe14_13957
  · exact stripe14_13959

theorem stripe14_1396 : Region roster14 14 1396 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe14_13975 : Region roster14 14 13975 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_13977 : Region roster14 14 13977 3 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe14_139797 : Region roster14 14 139797 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_1397997 : Region roster14 14 1397997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_1397999 : Region roster14 14 1397999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_139799 : Region roster14 14 139799 4 := by
  apply twig (by decide) (by decide) (by decide) [1397997,1397999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe14_1397997
  · exact stripe14_1397999

theorem stripe14_13979 : Region roster14 14 13979 3 := by
  apply twig (by decide) (by decide) (by decide) [139797,139799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe14_139797
  · exact stripe14_139799

theorem stripe14_1397 : Region roster14 14 1397 2 := by
  apply twig (by decide) (by decide) (by decide) [13975,13977,13979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe14_13975
  · exact stripe14_13977
  · exact stripe14_13979

theorem stripe14_1398 : Region roster14 14 1398 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe14_1399599 : Region roster14 14 1399599 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_139959 : Region roster14 14 139959 4 := by
  apply twig (by decide) (by decide) (by decide) [1399599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe14_1399599

theorem stripe14_13995 : Region roster14 14 13995 3 := by
  apply twig (by decide) (by decide) (by decide) [139959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe14_139959

theorem stripe14_139977 : Region roster14 14 139977 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_1399799 : Region roster14 14 1399799 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe14_1399799
end RecordPacking.Thin
