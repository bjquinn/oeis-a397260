import Scale10x4
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe10_98897 : Region roster10 10 98897 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_988989 : Region roster10 10 988989 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_98898 : Region roster10 10 98898 4 := by
  apply twig (by decide) (by decide) (by decide) [988989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_988989

theorem stripe10_988998 : Region roster10 10 988998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_988999 : Region roster10 10 988999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_98899 : Region roster10 10 98899 4 := by
  apply twig (by decide) (by decide) (by decide) [988998,988999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe10_988998
  · exact stripe10_988999

theorem stripe10_9889 : Region roster10 10 9889 3 := by
  apply twig (by decide) (by decide) (by decide) [98897,98898,98899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe10_98897
  · exact stripe10_98898
  · exact stripe10_98899

theorem stripe10_988 : Region roster10 10 988 2 := by
  apply twig (by decide) (by decide) (by decide) [9887,9888,9889] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe10_9887
  · exact stripe10_9888
  · exact stripe10_9889

theorem stripe10_9895 : Region roster10 10 9895 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_9896 : Region roster10 10 9896 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_98977 : Region roster10 10 98977 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_98978 : Region roster10 10 98978 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_989797 : Region roster10 10 989797 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_989799 : Region roster10 10 989799 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_98979 : Region roster10 10 98979 4 := by
  apply twig (by decide) (by decide) (by decide) [989797,989799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe10_989797
  · exact stripe10_989799

theorem stripe10_9897 : Region roster10 10 9897 3 := by
  apply twig (by decide) (by decide) (by decide) [98977,98978,98979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe10_98977
  · exact stripe10_98978
  · exact stripe10_98979

theorem stripe10_98987 : Region roster10 10 98987 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_989889 : Region roster10 10 989889 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_98988 : Region roster10 10 98988 4 := by
  apply twig (by decide) (by decide) (by decide) [989889] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_989889

theorem stripe10_989898 : Region roster10 10 989898 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_989899 : Region roster10 10 989899 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_98989 : Region roster10 10 98989 4 := by
  apply twig (by decide) (by decide) (by decide) [989898,989899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe10_989898
  · exact stripe10_989899

theorem stripe10_9898 : Region roster10 10 9898 3 := by
  apply twig (by decide) (by decide) (by decide) [98987,98988,98989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe10_98987
  · exact stripe10_98988
  · exact stripe10_98989

theorem stripe10_98996 : Region roster10 10 98996 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_989977 : Region roster10 10 989977 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_989979 : Region roster10 10 989979 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_98997 : Region roster10 10 98997 4 := by
  apply twig (by decide) (by decide) (by decide) [989977,989979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe10_989977
  · exact stripe10_989979

theorem stripe10_989987 : Region roster10 10 989987 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_989988 : Region roster10 10 989988 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_989989 : Region roster10 10 989989 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_98998 : Region roster10 10 98998 4 := by
  apply twig (by decide) (by decide) (by decide) [989987,989988,989989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe10_989987
  · exact stripe10_989988
  · exact stripe10_989989

theorem stripe10_989996 : Region roster10 10 989996 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe10_989996
end RecordPacking.Thin
