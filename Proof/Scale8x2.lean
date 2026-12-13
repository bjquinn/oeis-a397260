import Scale8x1
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe8_786 : Region roster8 8 786 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe8_7879 : Region roster8 8 7879 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_787 : Region roster8 8 787 2 := by
  apply twig (by decide) (by decide) (by decide) [7879] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_7879

theorem stripe8_788999 : Region roster8 8 788999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_78899 : Region roster8 8 78899 4 := by
  apply twig (by decide) (by decide) (by decide) [788999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_788999

theorem stripe8_7889 : Region roster8 8 7889 3 := by
  apply twig (by decide) (by decide) (by decide) [78899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_78899

theorem stripe8_788 : Region roster8 8 788 2 := by
  apply twig (by decide) (by decide) (by decide) [7889] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_7889

theorem stripe8_789799 : Region roster8 8 789799 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_78979 : Region roster8 8 78979 4 := by
  apply twig (by decide) (by decide) (by decide) [789799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_789799

theorem stripe8_7897 : Region roster8 8 7897 3 := by
  apply twig (by decide) (by decide) (by decide) [78979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_78979

theorem stripe8_789899 : Region roster8 8 789899 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_78989 : Region roster8 8 78989 4 := by
  apply twig (by decide) (by decide) (by decide) [789899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_789899

theorem stripe8_7898 : Region roster8 8 7898 3 := by
  apply twig (by decide) (by decide) (by decide) [78989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_78989

theorem stripe8_789979 : Region roster8 8 789979 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_78997 : Region roster8 8 78997 4 := by
  apply twig (by decide) (by decide) (by decide) [789979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_789979

theorem stripe8_789989 : Region roster8 8 789989 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_78998 : Region roster8 8 78998 4 := by
  apply twig (by decide) (by decide) (by decide) [789989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_789989

theorem stripe8_789997 : Region roster8 8 789997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_789998 : Region roster8 8 789998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_789999 : Region roster8 8 789999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_78999 : Region roster8 8 78999 4 := by
  apply twig (by decide) (by decide) (by decide) [789997,789998,789999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe8_789997
  · exact stripe8_789998
  · exact stripe8_789999

theorem stripe8_7899 : Region roster8 8 7899 3 := by
  apply twig (by decide) (by decide) (by decide) [78997,78998,78999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe8_78997
  · exact stripe8_78998
  · exact stripe8_78999

theorem stripe8_789 : Region roster8 8 789 2 := by
  apply twig (by decide) (by decide) (by decide) [7897,7898,7899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe8_7897
  · exact stripe8_7898
  · exact stripe8_7899

theorem stripe8_78 : Region roster8 8 78 1 := by
  apply twig (by decide) (by decide) (by decide) [785,786,787,788,789] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe8_785
  · exact stripe8_786
  · exact stripe8_787
  · exact stripe8_788
  · exact stripe8_789

theorem stripe8_791 : Region roster8 8 791 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe8_793 : Region roster8 8 793 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe8_794 : Region roster8 8 794 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe8_795999 : Region roster8 8 795999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_79599 : Region roster8 8 79599 4 := by
  apply twig (by decide) (by decide) (by decide) [795999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_795999

theorem stripe8_7959 : Region roster8 8 7959 3 := by
  apply twig (by decide) (by decide) (by decide) [79599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_79599

theorem stripe8_795 : Region roster8 8 795 2 := by
  apply twig (by decide) (by decide) (by decide) [7959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_7959

theorem stripe8_79699 : Region roster8 8 79699 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_7969 : Region roster8 8 7969 3 := by
  apply twig (by decide) (by decide) (by decide) [79699] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_79699

#print axioms stripe8_7969
end RecordPacking.Thin
