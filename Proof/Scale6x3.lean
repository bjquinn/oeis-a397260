import Scale6x2
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe6_59995 : Region roster6 6 59995 4 := by
  apply twig (by decide) (by decide) (by decide) [599959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe6_599959

theorem stripe6_599969 : Region roster6 6 599969 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_59996 : Region roster6 6 59996 4 := by
  apply twig (by decide) (by decide) (by decide) [599969] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe6_599969

theorem stripe6_599977 : Region roster6 6 599977 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_599979 : Region roster6 6 599979 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_59997 : Region roster6 6 59997 4 := by
  apply twig (by decide) (by decide) (by decide) [599977,599979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe6_599977
  · exact stripe6_599979

theorem stripe6_599986 : Region roster6 6 599986 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_599987 : Region roster6 6 599987 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_599989 : Region roster6 6 599989 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_59998 : Region roster6 6 59998 4 := by
  apply twig (by decide) (by decide) (by decide) [599986,599987,599989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe6_599986
  · exact stripe6_599987
  · exact stripe6_599989

theorem stripe6_599995 : Region roster6 6 599995 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_599996 : Region roster6 6 599996 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_599997 : Region roster6 6 599997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_599998 : Region roster6 6 599998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_599999 : Region roster6 6 599999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_59999 : Region roster6 6 59999 4 := by
  apply twig (by decide) (by decide) (by decide) [599995,599996,599997,599998,599999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe6_599995
  · exact stripe6_599996
  · exact stripe6_599997
  · exact stripe6_599998
  · exact stripe6_599999

theorem stripe6_5999 : Region roster6 6 5999 3 := by
  apply twig (by decide) (by decide) (by decide) [59995,59996,59997,59998,59999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe6_59995
  · exact stripe6_59996
  · exact stripe6_59997
  · exact stripe6_59998
  · exact stripe6_59999

theorem stripe6_599 : Region roster6 6 599 2 := by
  apply twig (by decide) (by decide) (by decide) [5993,5995,5996,5997,5998,5999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe6_5993
  · exact stripe6_5995
  · exact stripe6_5996
  · exact stripe6_5997
  · exact stripe6_5998
  · exact stripe6_5999

theorem stripe6_59 : Region roster6 6 59 1 := by
  apply twig (by decide) (by decide) (by decide) [591,592,593,594,595,596,597,598,599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe6_591
  · exact stripe6_592
  · exact stripe6_593
  · exact stripe6_594
  · exact stripe6_595
  · exact stripe6_596
  · exact stripe6_597
  · exact stripe6_598
  · exact stripe6_599

theorem stripe6_5 : Region roster6 6 5 0 := by
  apply twig (by decide) (by decide) (by decide) [50,51,52,53,54,55,56,57,58,59] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe6_50
  · exact stripe6_51
  · exact stripe6_52
  · exact stripe6_53
  · exact stripe6_54
  · exact stripe6_55
  · exact stripe6_56
  · exact stripe6_57
  · exact stripe6_58
  · exact stripe6_59

#print axioms stripe6_5
end RecordPacking.Thin
