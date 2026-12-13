import Scale10x3
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe10_979989 : Region roster10 10 979989 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_97998 : Region roster10 10 97998 4 := by
  apply twig (by decide) (by decide) (by decide) [979989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_979989

theorem stripe10_979995 : Region roster10 10 979995 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_979997 : Region roster10 10 979997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_979998 : Region roster10 10 979998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_979999 : Region roster10 10 979999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_97999 : Region roster10 10 97999 4 := by
  apply twig (by decide) (by decide) (by decide) [979995,979997,979998,979999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe10_979995
  · exact stripe10_979997
  · exact stripe10_979998
  · exact stripe10_979999

theorem stripe10_9799 : Region roster10 10 9799 3 := by
  apply twig (by decide) (by decide) (by decide) [97995,97996,97997,97998,97999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe10_97995
  · exact stripe10_97996
  · exact stripe10_97997
  · exact stripe10_97998
  · exact stripe10_97999

theorem stripe10_979 : Region roster10 10 979 2 := by
  apply twig (by decide) (by decide) (by decide) [9795,9796,9797,9798,9799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe10_9795
  · exact stripe10_9796
  · exact stripe10_9797
  · exact stripe10_9798
  · exact stripe10_9799

theorem stripe10_97 : Region roster10 10 97 1 := by
  apply twig (by decide) (by decide) (by decide) [973,974,975,976,977,978,979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe10_973
  · exact stripe10_974
  · exact stripe10_975
  · exact stripe10_976
  · exact stripe10_977
  · exact stripe10_978
  · exact stripe10_979

theorem stripe10_983 : Region roster10 10 983 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe10_984 : Region roster10 10 984 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe10_985 : Region roster10 10 985 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe10_9869 : Region roster10 10 9869 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_986 : Region roster10 10 986 2 := by
  apply twig (by decide) (by decide) (by decide) [9869] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_9869

theorem stripe10_9877 : Region roster10 10 9877 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_9878 : Region roster10 10 9878 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_98798 : Region roster10 10 98798 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_987998 : Region roster10 10 987998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_987999 : Region roster10 10 987999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_98799 : Region roster10 10 98799 4 := by
  apply twig (by decide) (by decide) (by decide) [987998,987999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe10_987998
  · exact stripe10_987999

theorem stripe10_9879 : Region roster10 10 9879 3 := by
  apply twig (by decide) (by decide) (by decide) [98798,98799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe10_98798
  · exact stripe10_98799

theorem stripe10_987 : Region roster10 10 987 2 := by
  apply twig (by decide) (by decide) (by decide) [9877,9878,9879] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe10_9877
  · exact stripe10_9878
  · exact stripe10_9879

theorem stripe10_9887 : Region roster10 10 9887 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_988899 : Region roster10 10 988899 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_98889 : Region roster10 10 98889 4 := by
  apply twig (by decide) (by decide) (by decide) [988899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_988899

theorem stripe10_9888 : Region roster10 10 9888 3 := by
  apply twig (by decide) (by decide) (by decide) [98889] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_98889

#print axioms stripe10_9888
end RecordPacking.Thin
