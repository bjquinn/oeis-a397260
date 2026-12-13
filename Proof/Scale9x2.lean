import Scale9x1
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe9_8996 : Region roster9 9 8996 3 := by
  apply twig (by decide) (by decide) (by decide) [89969] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe9_89969

theorem stripe9_899799 : Region roster9 9 899799 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe9_89979 : Region roster9 9 89979 4 := by
  apply twig (by decide) (by decide) (by decide) [899799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe9_899799

theorem stripe9_8997 : Region roster9 9 8997 3 := by
  apply twig (by decide) (by decide) (by decide) [89979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe9_89979

theorem stripe9_899879 : Region roster9 9 899879 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe9_89987 : Region roster9 9 89987 4 := by
  apply twig (by decide) (by decide) (by decide) [899879] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe9_899879

theorem stripe9_899899 : Region roster9 9 899899 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe9_89989 : Region roster9 9 89989 4 := by
  apply twig (by decide) (by decide) (by decide) [899899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe9_899899

theorem stripe9_8998 : Region roster9 9 8998 3 := by
  apply twig (by decide) (by decide) (by decide) [89987,89989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe9_89987
  · exact stripe9_89989

theorem stripe9_899969 : Region roster9 9 899969 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe9_89996 : Region roster9 9 89996 4 := by
  apply twig (by decide) (by decide) (by decide) [899969] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe9_899969

theorem stripe9_899979 : Region roster9 9 899979 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe9_89997 : Region roster9 9 89997 4 := by
  apply twig (by decide) (by decide) (by decide) [899979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe9_899979

theorem stripe9_899987 : Region roster9 9 899987 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe9_899988 : Region roster9 9 899988 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe9_899989 : Region roster9 9 899989 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe9_89998 : Region roster9 9 89998 4 := by
  apply twig (by decide) (by decide) (by decide) [899987,899988,899989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe9_899987
  · exact stripe9_899988
  · exact stripe9_899989

theorem stripe9_899996 : Region roster9 9 899996 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe9_899997 : Region roster9 9 899997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe9_899998 : Region roster9 9 899998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe9_899999 : Region roster9 9 899999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe9_89999 : Region roster9 9 89999 4 := by
  apply twig (by decide) (by decide) (by decide) [899996,899997,899998,899999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe9_899996
  · exact stripe9_899997
  · exact stripe9_899998
  · exact stripe9_899999

theorem stripe9_8999 : Region roster9 9 8999 3 := by
  apply twig (by decide) (by decide) (by decide) [89996,89997,89998,89999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe9_89996
  · exact stripe9_89997
  · exact stripe9_89998
  · exact stripe9_89999

theorem stripe9_899 : Region roster9 9 899 2 := by
  apply twig (by decide) (by decide) (by decide) [8995,8996,8997,8998,8999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe9_8995
  · exact stripe9_8996
  · exact stripe9_8997
  · exact stripe9_8998
  · exact stripe9_8999

theorem stripe9_89 : Region roster9 9 89 1 := by
  apply twig (by decide) (by decide) (by decide) [893,894,895,896,897,898,899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe9_893
  · exact stripe9_894
  · exact stripe9_895
  · exact stripe9_896
  · exact stripe9_897
  · exact stripe9_898
  · exact stripe9_899

theorem stripe9_8 : Region roster9 9 8 0 := by
  apply twig (by decide) (by decide) (by decide) [80,81,82,83,84,85,86,87,88,89] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe9_80
  · exact stripe9_81
  · exact stripe9_82
  · exact stripe9_83
  · exact stripe9_84
  · exact stripe9_85
  · exact stripe9_86
  · exact stripe9_87
  · exact stripe9_88
  · exact stripe9_89

#print axioms stripe9_8
end RecordPacking.Thin
