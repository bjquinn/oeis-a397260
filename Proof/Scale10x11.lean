import Scale10x10
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe10_999987 : Region roster10 10 999987 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_999988 : Region roster10 10 999988 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_999989 : Region roster10 10 999989 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99998 : Region roster10 10 99998 4 := by
  apply twig (by decide) (by decide) (by decide) [999987,999988,999989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe10_999987
  · exact stripe10_999988
  · exact stripe10_999989

theorem stripe10_999995 : Region roster10 10 999995 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_999996 : Region roster10 10 999996 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_999997 : Region roster10 10 999997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_999998 : Region roster10 10 999998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_999999 : Region roster10 10 999999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99999 : Region roster10 10 99999 4 := by
  apply twig (by decide) (by decide) (by decide) [999995,999996,999997,999998,999999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe10_999995
  · exact stripe10_999996
  · exact stripe10_999997
  · exact stripe10_999998
  · exact stripe10_999999

theorem stripe10_9999 : Region roster10 10 9999 3 := by
  apply twig (by decide) (by decide) (by decide) [99995,99996,99997,99998,99999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe10_99995
  · exact stripe10_99996
  · exact stripe10_99997
  · exact stripe10_99998
  · exact stripe10_99999

theorem stripe10_999 : Region roster10 10 999 2 := by
  apply twig (by decide) (by decide) (by decide) [9993,9994,9995,9996,9997,9998,9999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe10_9993
  · exact stripe10_9994
  · exact stripe10_9995
  · exact stripe10_9996
  · exact stripe10_9997
  · exact stripe10_9998
  · exact stripe10_9999

theorem stripe10_99 : Region roster10 10 99 1 := by
  apply twig (by decide) (by decide) (by decide) [991,993,994,995,996,997,998,999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe10_991
  · exact stripe10_993
  · exact stripe10_994
  · exact stripe10_995
  · exact stripe10_996
  · exact stripe10_997
  · exact stripe10_998
  · exact stripe10_999

theorem stripe10_9 : Region roster10 10 9 0 := by
  apply twig (by decide) (by decide) (by decide) [90,91,92,93,94,95,96,97,98,99] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe10_90
  · exact stripe10_91
  · exact stripe10_92
  · exact stripe10_93
  · exact stripe10_94
  · exact stripe10_95
  · exact stripe10_96
  · exact stripe10_97
  · exact stripe10_98
  · exact stripe10_99

#print axioms stripe10_9
end RecordPacking.Thin
