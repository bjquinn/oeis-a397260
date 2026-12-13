import Scale10x1
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe10_973 : Region roster10 10 973 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe10_974 : Region roster10 10 974 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe10_975999 : Region roster10 10 975999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_97599 : Region roster10 10 97599 4 := by
  apply twig (by decide) (by decide) (by decide) [975999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_975999

theorem stripe10_9759 : Region roster10 10 9759 3 := by
  apply twig (by decide) (by decide) (by decide) [97599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_97599

theorem stripe10_975 : Region roster10 10 975 2 := by
  apply twig (by decide) (by decide) (by decide) [9759] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_9759

theorem stripe10_9769 : Region roster10 10 9769 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_976 : Region roster10 10 976 2 := by
  apply twig (by decide) (by decide) (by decide) [9769] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_9769

theorem stripe10_977799 : Region roster10 10 977799 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_97779 : Region roster10 10 97779 4 := by
  apply twig (by decide) (by decide) (by decide) [977799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_977799

theorem stripe10_9777 : Region roster10 10 9777 3 := by
  apply twig (by decide) (by decide) (by decide) [97779] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_97779

theorem stripe10_977899 : Region roster10 10 977899 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_97789 : Region roster10 10 97789 4 := by
  apply twig (by decide) (by decide) (by decide) [977899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_977899

theorem stripe10_9778 : Region roster10 10 9778 3 := by
  apply twig (by decide) (by decide) (by decide) [97789] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_97789

theorem stripe10_977979 : Region roster10 10 977979 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_97797 : Region roster10 10 97797 4 := by
  apply twig (by decide) (by decide) (by decide) [977979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_977979

theorem stripe10_97798 : Region roster10 10 97798 4 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe10_977997 : Region roster10 10 977997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_977998 : Region roster10 10 977998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_977999 : Region roster10 10 977999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_97799 : Region roster10 10 97799 4 := by
  apply twig (by decide) (by decide) (by decide) [977997,977998,977999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe10_977997
  · exact stripe10_977998
  · exact stripe10_977999

theorem stripe10_9779 : Region roster10 10 9779 3 := by
  apply twig (by decide) (by decide) (by decide) [97797,97798,97799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe10_97797
  · exact stripe10_97798
  · exact stripe10_97799

theorem stripe10_977 : Region roster10 10 977 2 := by
  apply twig (by decide) (by decide) (by decide) [9777,9778,9779] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe10_9777
  · exact stripe10_9778
  · exact stripe10_9779

theorem stripe10_9787 : Region roster10 10 9787 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_9788 : Region roster10 10 9788 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_97897 : Region roster10 10 97897 4 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe10_97898 : Region roster10 10 97898 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_978997 : Region roster10 10 978997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe10_978997
end RecordPacking.Thin
