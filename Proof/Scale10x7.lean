import Scale10x6
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe10_9969 : Region roster10 10 9969 3 := by
  apply twig (by decide) (by decide) (by decide) [99699] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_99699

theorem stripe10_996 : Region roster10 10 996 2 := by
  apply twig (by decide) (by decide) (by decide) [9968,9969] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe10_9968
  · exact stripe10_9969

theorem stripe10_997599 : Region roster10 10 997599 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99759 : Region roster10 10 99759 4 := by
  apply twig (by decide) (by decide) (by decide) [997599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_997599

theorem stripe10_9975 : Region roster10 10 9975 3 := by
  apply twig (by decide) (by decide) (by decide) [99759] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_99759

theorem stripe10_9976 : Region roster10 10 9976 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_997779 : Region roster10 10 997779 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99777 : Region roster10 10 99777 4 := by
  apply twig (by decide) (by decide) (by decide) [997779] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_997779

theorem stripe10_997797 : Region roster10 10 997797 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_997799 : Region roster10 10 997799 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99779 : Region roster10 10 99779 4 := by
  apply twig (by decide) (by decide) (by decide) [997797,997799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe10_997797
  · exact stripe10_997799

theorem stripe10_9977 : Region roster10 10 9977 3 := by
  apply twig (by decide) (by decide) (by decide) [99777,99779] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe10_99777
  · exact stripe10_99779

theorem stripe10_99787 : Region roster10 10 99787 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99788 : Region roster10 10 99788 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_997897 : Region roster10 10 997897 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_997898 : Region roster10 10 997898 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_997899 : Region roster10 10 997899 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99789 : Region roster10 10 99789 4 := by
  apply twig (by decide) (by decide) (by decide) [997897,997898,997899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe10_997897
  · exact stripe10_997898
  · exact stripe10_997899

theorem stripe10_9978 : Region roster10 10 9978 3 := by
  apply twig (by decide) (by decide) (by decide) [99787,99788,99789] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe10_99787
  · exact stripe10_99788
  · exact stripe10_99789

theorem stripe10_997959 : Region roster10 10 997959 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99795 : Region roster10 10 99795 4 := by
  apply twig (by decide) (by decide) (by decide) [997959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_997959

theorem stripe10_997977 : Region roster10 10 997977 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_997979 : Region roster10 10 997979 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99797 : Region roster10 10 99797 4 := by
  apply twig (by decide) (by decide) (by decide) [997977,997979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe10_997977
  · exact stripe10_997979

theorem stripe10_997989 : Region roster10 10 997989 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99798 : Region roster10 10 99798 4 := by
  apply twig (by decide) (by decide) (by decide) [997989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_997989

theorem stripe10_997995 : Region roster10 10 997995 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_997997 : Region roster10 10 997997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_997998 : Region roster10 10 997998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe10_997998
end RecordPacking.Thin
