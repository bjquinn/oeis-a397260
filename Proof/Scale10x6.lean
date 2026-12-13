import Scale10x5
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe10_989997 : Region roster10 10 989997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_989998 : Region roster10 10 989998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_989999 : Region roster10 10 989999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_98999 : Region roster10 10 98999 4 := by
  apply twig (by decide) (by decide) (by decide) [989996,989997,989998,989999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe10_989996
  · exact stripe10_989997
  · exact stripe10_989998
  · exact stripe10_989999

theorem stripe10_9899 : Region roster10 10 9899 3 := by
  apply twig (by decide) (by decide) (by decide) [98996,98997,98998,98999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe10_98996
  · exact stripe10_98997
  · exact stripe10_98998
  · exact stripe10_98999

theorem stripe10_989 : Region roster10 10 989 2 := by
  apply twig (by decide) (by decide) (by decide) [9895,9896,9897,9898,9899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe10_9895
  · exact stripe10_9896
  · exact stripe10_9897
  · exact stripe10_9898
  · exact stripe10_9899

theorem stripe10_98 : Region roster10 10 98 1 := by
  apply twig (by decide) (by decide) (by decide) [983,984,985,986,987,988,989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe10_983
  · exact stripe10_984
  · exact stripe10_985
  · exact stripe10_986
  · exact stripe10_987
  · exact stripe10_988
  · exact stripe10_989

theorem stripe10_991 : Region roster10 10 991 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe10_9939 : Region roster10 10 9939 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_993 : Region roster10 10 993 2 := by
  apply twig (by decide) (by decide) (by decide) [9939] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_9939

theorem stripe10_994 : Region roster10 10 994 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe10_9955 : Region roster10 10 9955 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_995799 : Region roster10 10 995799 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99579 : Region roster10 10 99579 4 := by
  apply twig (by decide) (by decide) (by decide) [995799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_995799

theorem stripe10_9957 : Region roster10 10 9957 3 := by
  apply twig (by decide) (by decide) (by decide) [99579] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_99579

theorem stripe10_9958 : Region roster10 10 9958 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_995979 : Region roster10 10 995979 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99597 : Region roster10 10 99597 4 := by
  apply twig (by decide) (by decide) (by decide) [995979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_995979

theorem stripe10_995997 : Region roster10 10 995997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_995999 : Region roster10 10 995999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99599 : Region roster10 10 99599 4 := by
  apply twig (by decide) (by decide) (by decide) [995997,995999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe10_995997
  · exact stripe10_995999

theorem stripe10_9959 : Region roster10 10 9959 3 := by
  apply twig (by decide) (by decide) (by decide) [99597,99599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe10_99597
  · exact stripe10_99599

theorem stripe10_995 : Region roster10 10 995 2 := by
  apply twig (by decide) (by decide) (by decide) [9955,9957,9958,9959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe10_9955
  · exact stripe10_9957
  · exact stripe10_9958
  · exact stripe10_9959

theorem stripe10_9968 : Region roster10 10 9968 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_996999 : Region roster10 10 996999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99699 : Region roster10 10 99699 4 := by
  apply twig (by decide) (by decide) (by decide) [996999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_996999

#print axioms stripe10_99699
end RecordPacking.Thin
