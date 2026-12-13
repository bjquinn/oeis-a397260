import Scale16x26
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_1597979 : Region roster16 16 1597979 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159797 : Region roster16 16 159797 4 := by
  apply twig (by decide) (by decide) (by decide) [1597975,1597977,1597979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1597975
  · exact stripe16_1597977
  · exact stripe16_1597979

theorem stripe16_1597989 : Region roster16 16 1597989 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159798 : Region roster16 16 159798 4 := by
  apply twig (by decide) (by decide) (by decide) [1597989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1597989

theorem stripe16_1597991 : Region roster16 16 1597991 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1597993 : Region roster16 16 1597993 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1597995 : Region roster16 16 1597995 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1597997 : Region roster16 16 1597997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1597998 : Region roster16 16 1597998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1597999 : Region roster16 16 1597999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159799 : Region roster16 16 159799 4 := by
  apply twig (by decide) (by decide) (by decide) [1597991,1597993,1597995,1597997,1597998,1597999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe16_1597991
  · exact stripe16_1597993
  · exact stripe16_1597995
  · exact stripe16_1597997
  · exact stripe16_1597998
  · exact stripe16_1597999

theorem stripe16_15979 : Region roster16 16 15979 3 := by
  apply twig (by decide) (by decide) (by decide) [159791,159793,159795,159797,159798,159799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe16_159791
  · exact stripe16_159793
  · exact stripe16_159795
  · exact stripe16_159797
  · exact stripe16_159798
  · exact stripe16_159799

theorem stripe16_1597 : Region roster16 16 1597 2 := by
  apply twig (by decide) (by decide) (by decide) [15971,15973,15974,15975,15976,15977,15978,15979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe16_15971
  · exact stripe16_15973
  · exact stripe16_15974
  · exact stripe16_15975
  · exact stripe16_15976
  · exact stripe16_15977
  · exact stripe16_15978
  · exact stripe16_15979

theorem stripe16_15983 : Region roster16 16 15983 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15986 : Region roster16 16 15986 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1598799 : Region roster16 16 1598799 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe16_1598799
end RecordPacking.Thin
