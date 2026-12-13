import Scale6x1
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe6_597997 : Region roster6 6 597997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_597999 : Region roster6 6 597999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_59799 : Region roster6 6 59799 4 := by
  apply twig (by decide) (by decide) (by decide) [597997,597999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe6_597997
  · exact stripe6_597999

theorem stripe6_5979 : Region roster6 6 5979 3 := by
  apply twig (by decide) (by decide) (by decide) [59797,59799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe6_59797
  · exact stripe6_59799

theorem stripe6_597 : Region roster6 6 597 2 := by
  apply twig (by decide) (by decide) (by decide) [5975,5977,5978,5979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe6_5975
  · exact stripe6_5977
  · exact stripe6_5978
  · exact stripe6_5979

theorem stripe6_5986 : Region roster6 6 5986 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_59878 : Region roster6 6 59878 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_598798 : Region roster6 6 598798 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_598799 : Region roster6 6 598799 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_59879 : Region roster6 6 59879 4 := by
  apply twig (by decide) (by decide) (by decide) [598798,598799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe6_598798
  · exact stripe6_598799

theorem stripe6_5987 : Region roster6 6 5987 3 := by
  apply twig (by decide) (by decide) (by decide) [59878,59879] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe6_59878
  · exact stripe6_59879

theorem stripe6_5988 : Region roster6 6 5988 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_598999 : Region roster6 6 598999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_59899 : Region roster6 6 59899 4 := by
  apply twig (by decide) (by decide) (by decide) [598999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe6_598999

theorem stripe6_5989 : Region roster6 6 5989 3 := by
  apply twig (by decide) (by decide) (by decide) [59899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe6_59899

theorem stripe6_598 : Region roster6 6 598 2 := by
  apply twig (by decide) (by decide) (by decide) [5986,5987,5988,5989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe6_5986
  · exact stripe6_5987
  · exact stripe6_5988
  · exact stripe6_5989

theorem stripe6_5993 : Region roster6 6 5993 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_59959 : Region roster6 6 59959 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_5995 : Region roster6 6 5995 3 := by
  apply twig (by decide) (by decide) (by decide) [59959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe6_59959

theorem stripe6_599699 : Region roster6 6 599699 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_59969 : Region roster6 6 59969 4 := by
  apply twig (by decide) (by decide) (by decide) [599699] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe6_599699

theorem stripe6_5996 : Region roster6 6 5996 3 := by
  apply twig (by decide) (by decide) (by decide) [59969] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe6_59969

theorem stripe6_599779 : Region roster6 6 599779 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_59977 : Region roster6 6 59977 4 := by
  apply twig (by decide) (by decide) (by decide) [599779] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe6_599779

theorem stripe6_599797 : Region roster6 6 599797 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_599799 : Region roster6 6 599799 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_59979 : Region roster6 6 59979 4 := by
  apply twig (by decide) (by decide) (by decide) [599797,599799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe6_599797
  · exact stripe6_599799

theorem stripe6_5997 : Region roster6 6 5997 3 := by
  apply twig (by decide) (by decide) (by decide) [59977,59979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe6_59977
  · exact stripe6_59979

theorem stripe6_59986 : Region roster6 6 59986 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_599878 : Region roster6 6 599878 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_599879 : Region roster6 6 599879 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_59987 : Region roster6 6 59987 4 := by
  apply twig (by decide) (by decide) (by decide) [599878,599879] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe6_599878
  · exact stripe6_599879

theorem stripe6_599899 : Region roster6 6 599899 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_59989 : Region roster6 6 59989 4 := by
  apply twig (by decide) (by decide) (by decide) [599899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe6_599899

theorem stripe6_5998 : Region roster6 6 5998 3 := by
  apply twig (by decide) (by decide) (by decide) [59986,59987,59989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe6_59986
  · exact stripe6_59987
  · exact stripe6_59989

theorem stripe6_599959 : Region roster6 6 599959 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe6_599959
end RecordPacking.Thin
