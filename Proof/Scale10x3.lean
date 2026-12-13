import Scale10x2
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe10_978999 : Region roster10 10 978999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_97899 : Region roster10 10 97899 4 := by
  apply twig (by decide) (by decide) (by decide) [978997,978999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe10_978997
  · exact stripe10_978999

theorem stripe10_9789 : Region roster10 10 9789 3 := by
  apply twig (by decide) (by decide) (by decide) [97897,97898,97899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe10_97897
  · exact stripe10_97898
  · exact stripe10_97899

theorem stripe10_978 : Region roster10 10 978 2 := by
  apply twig (by decide) (by decide) (by decide) [9787,9788,9789] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe10_9787
  · exact stripe10_9788
  · exact stripe10_9789

theorem stripe10_979599 : Region roster10 10 979599 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_97959 : Region roster10 10 97959 4 := by
  apply twig (by decide) (by decide) (by decide) [979599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_979599

theorem stripe10_9795 : Region roster10 10 9795 3 := by
  apply twig (by decide) (by decide) (by decide) [97959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_97959

theorem stripe10_97969 : Region roster10 10 97969 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_9796 : Region roster10 10 9796 3 := by
  apply twig (by decide) (by decide) (by decide) [97969] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_97969

theorem stripe10_979779 : Region roster10 10 979779 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_97977 : Region roster10 10 97977 4 := by
  apply twig (by decide) (by decide) (by decide) [979779] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_979779

theorem stripe10_979789 : Region roster10 10 979789 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_97978 : Region roster10 10 97978 4 := by
  apply twig (by decide) (by decide) (by decide) [979789] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_979789

theorem stripe10_979797 : Region roster10 10 979797 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_979798 : Region roster10 10 979798 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_979799 : Region roster10 10 979799 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_97979 : Region roster10 10 97979 4 := by
  apply twig (by decide) (by decide) (by decide) [979797,979798,979799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe10_979797
  · exact stripe10_979798
  · exact stripe10_979799

theorem stripe10_9797 : Region roster10 10 9797 3 := by
  apply twig (by decide) (by decide) (by decide) [97977,97978,97979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe10_97977
  · exact stripe10_97978
  · exact stripe10_97979

theorem stripe10_979899 : Region roster10 10 979899 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_97989 : Region roster10 10 97989 4 := by
  apply twig (by decide) (by decide) (by decide) [979899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_979899

theorem stripe10_9798 : Region roster10 10 9798 3 := by
  apply twig (by decide) (by decide) (by decide) [97989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_97989

theorem stripe10_979959 : Region roster10 10 979959 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_97995 : Region roster10 10 97995 4 := by
  apply twig (by decide) (by decide) (by decide) [979959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_979959

theorem stripe10_97996 : Region roster10 10 97996 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_979977 : Region roster10 10 979977 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_979978 : Region roster10 10 979978 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_979979 : Region roster10 10 979979 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_97997 : Region roster10 10 97997 4 := by
  apply twig (by decide) (by decide) (by decide) [979977,979978,979979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe10_979977
  · exact stripe10_979978
  · exact stripe10_979979

#print axioms stripe10_97997
end RecordPacking.Thin
