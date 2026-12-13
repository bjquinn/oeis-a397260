import Scale10x7
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe10_997999 : Region roster10 10 997999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99799 : Region roster10 10 99799 4 := by
  apply twig (by decide) (by decide) (by decide) [997995,997997,997998,997999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe10_997995
  · exact stripe10_997997
  · exact stripe10_997998
  · exact stripe10_997999

theorem stripe10_9979 : Region roster10 10 9979 3 := by
  apply twig (by decide) (by decide) (by decide) [99795,99797,99798,99799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe10_99795
  · exact stripe10_99797
  · exact stripe10_99798
  · exact stripe10_99799

theorem stripe10_997 : Region roster10 10 997 2 := by
  apply twig (by decide) (by decide) (by decide) [9975,9976,9977,9978,9979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe10_9975
  · exact stripe10_9976
  · exact stripe10_9977
  · exact stripe10_9978
  · exact stripe10_9979

theorem stripe10_9986 : Region roster10 10 9986 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99878 : Region roster10 10 99878 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_998799 : Region roster10 10 998799 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99879 : Region roster10 10 99879 4 := by
  apply twig (by decide) (by decide) (by decide) [998799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_998799

theorem stripe10_9987 : Region roster10 10 9987 3 := by
  apply twig (by decide) (by decide) (by decide) [99878,99879] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe10_99878
  · exact stripe10_99879

theorem stripe10_99887 : Region roster10 10 99887 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_998889 : Region roster10 10 998889 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99888 : Region roster10 10 99888 4 := by
  apply twig (by decide) (by decide) (by decide) [998889] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_998889

theorem stripe10_998898 : Region roster10 10 998898 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_998899 : Region roster10 10 998899 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99889 : Region roster10 10 99889 4 := by
  apply twig (by decide) (by decide) (by decide) [998898,998899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe10_998898
  · exact stripe10_998899

theorem stripe10_9988 : Region roster10 10 9988 3 := by
  apply twig (by decide) (by decide) (by decide) [99887,99888,99889] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe10_99887
  · exact stripe10_99888
  · exact stripe10_99889

theorem stripe10_99896 : Region roster10 10 99896 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_998977 : Region roster10 10 998977 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_998978 : Region roster10 10 998978 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_998979 : Region roster10 10 998979 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99897 : Region roster10 10 99897 4 := by
  apply twig (by decide) (by decide) (by decide) [998977,998978,998979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe10_998977
  · exact stripe10_998978
  · exact stripe10_998979

theorem stripe10_998988 : Region roster10 10 998988 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_998989 : Region roster10 10 998989 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99898 : Region roster10 10 99898 4 := by
  apply twig (by decide) (by decide) (by decide) [998988,998989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe10_998988
  · exact stripe10_998989

theorem stripe10_998997 : Region roster10 10 998997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_998998 : Region roster10 10 998998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_998999 : Region roster10 10 998999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe10_998999
end RecordPacking.Thin
