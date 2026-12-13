import Scale10x0
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe10_9597 : Region roster10 10 9597 3 := by
  apply twig (by decide) (by decide) (by decide) [95979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_95979

theorem stripe10_9598 : Region roster10 10 9598 3 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe10_95995 : Region roster10 10 95995 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_959979 : Region roster10 10 959979 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_95997 : Region roster10 10 95997 4 := by
  apply twig (by decide) (by decide) (by decide) [959979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_959979

theorem stripe10_95998 : Region roster10 10 95998 4 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe10_959995 : Region roster10 10 959995 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_959997 : Region roster10 10 959997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_959998 : Region roster10 10 959998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_959999 : Region roster10 10 959999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_95999 : Region roster10 10 95999 4 := by
  apply twig (by decide) (by decide) (by decide) [959995,959997,959998,959999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe10_959995
  · exact stripe10_959997
  · exact stripe10_959998
  · exact stripe10_959999

theorem stripe10_9599 : Region roster10 10 9599 3 := by
  apply twig (by decide) (by decide) (by decide) [95995,95997,95998,95999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe10_95995
  · exact stripe10_95997
  · exact stripe10_95998
  · exact stripe10_95999

theorem stripe10_959 : Region roster10 10 959 2 := by
  apply twig (by decide) (by decide) (by decide) [9595,9597,9598,9599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe10_9595
  · exact stripe10_9597
  · exact stripe10_9598
  · exact stripe10_9599

theorem stripe10_95 : Region roster10 10 95 1 := by
  apply twig (by decide) (by decide) (by decide) [951,953,954,955,956,957,958,959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe10_951
  · exact stripe10_953
  · exact stripe10_954
  · exact stripe10_955
  · exact stripe10_956
  · exact stripe10_957
  · exact stripe10_958
  · exact stripe10_959

theorem stripe10_965 : Region roster10 10 965 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe10_966 : Region roster10 10 966 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe10_9679 : Region roster10 10 9679 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_967 : Region roster10 10 967 2 := by
  apply twig (by decide) (by decide) (by decide) [9679] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_9679

theorem stripe10_9689 : Region roster10 10 9689 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_968 : Region roster10 10 968 2 := by
  apply twig (by decide) (by decide) (by decide) [9689] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_9689

theorem stripe10_9697 : Region roster10 10 9697 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_969999 : Region roster10 10 969999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_96999 : Region roster10 10 96999 4 := by
  apply twig (by decide) (by decide) (by decide) [969999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_969999

theorem stripe10_9699 : Region roster10 10 9699 3 := by
  apply twig (by decide) (by decide) (by decide) [96999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_96999

theorem stripe10_969 : Region roster10 10 969 2 := by
  apply twig (by decide) (by decide) (by decide) [9697,9699] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe10_9697
  · exact stripe10_9699

theorem stripe10_96 : Region roster10 10 96 1 := by
  apply twig (by decide) (by decide) (by decide) [965,966,967,968,969] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe10_965
  · exact stripe10_966
  · exact stripe10_967
  · exact stripe10_968
  · exact stripe10_969

#print axioms stripe10_96
end RecordPacking.Thin
