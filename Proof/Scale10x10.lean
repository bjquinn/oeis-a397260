import Scale10x9
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe10_999799 : Region roster10 10 999799 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99979 : Region roster10 10 99979 4 := by
  apply twig (by decide) (by decide) (by decide) [999795,999797,999798,999799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe10_999795
  · exact stripe10_999797
  · exact stripe10_999798
  · exact stripe10_999799

theorem stripe10_9997 : Region roster10 10 9997 3 := by
  apply twig (by decide) (by decide) (by decide) [99975,99977,99978,99979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe10_99975
  · exact stripe10_99977
  · exact stripe10_99978
  · exact stripe10_99979

theorem stripe10_999879 : Region roster10 10 999879 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99987 : Region roster10 10 99987 4 := by
  apply twig (by decide) (by decide) (by decide) [999879] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_999879

theorem stripe10_999888 : Region roster10 10 999888 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_999889 : Region roster10 10 999889 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99988 : Region roster10 10 99988 4 := by
  apply twig (by decide) (by decide) (by decide) [999888,999889] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe10_999888
  · exact stripe10_999889

theorem stripe10_999897 : Region roster10 10 999897 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_999898 : Region roster10 10 999898 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_999899 : Region roster10 10 999899 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99989 : Region roster10 10 99989 4 := by
  apply twig (by decide) (by decide) (by decide) [999897,999898,999899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe10_999897
  · exact stripe10_999898
  · exact stripe10_999899

theorem stripe10_9998 : Region roster10 10 9998 3 := by
  apply twig (by decide) (by decide) (by decide) [99987,99988,99989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe10_99987
  · exact stripe10_99988
  · exact stripe10_99989

theorem stripe10_999957 : Region roster10 10 999957 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_999959 : Region roster10 10 999959 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99995 : Region roster10 10 99995 4 := by
  apply twig (by decide) (by decide) (by decide) [999957,999959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe10_999957
  · exact stripe10_999959

theorem stripe10_999969 : Region roster10 10 999969 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99996 : Region roster10 10 99996 4 := by
  apply twig (by decide) (by decide) (by decide) [999969] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_999969

theorem stripe10_999975 : Region roster10 10 999975 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_999977 : Region roster10 10 999977 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_999978 : Region roster10 10 999978 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_999979 : Region roster10 10 999979 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99997 : Region roster10 10 99997 4 := by
  apply twig (by decide) (by decide) (by decide) [999975,999977,999978,999979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe10_999975
  · exact stripe10_999977
  · exact stripe10_999978
  · exact stripe10_999979

#print axioms stripe10_99997
end RecordPacking.Thin
