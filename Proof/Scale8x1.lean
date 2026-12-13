import Scale8x0
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe8_77799 : Region roster8 8 77799 4 := by
  apply twig (by decide) (by decide) (by decide) [777999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_777999

theorem stripe8_7779 : Region roster8 8 7779 3 := by
  apply twig (by decide) (by decide) (by decide) [77799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_77799

theorem stripe8_777 : Region roster8 8 777 2 := by
  apply twig (by decide) (by decide) (by decide) [7779] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_7779

theorem stripe8_7787 : Region roster8 8 7787 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_778999 : Region roster8 8 778999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_77899 : Region roster8 8 77899 4 := by
  apply twig (by decide) (by decide) (by decide) [778999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_778999

theorem stripe8_7789 : Region roster8 8 7789 3 := by
  apply twig (by decide) (by decide) (by decide) [77899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_77899

theorem stripe8_778 : Region roster8 8 778 2 := by
  apply twig (by decide) (by decide) (by decide) [7787,7789] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe8_7787
  · exact stripe8_7789

theorem stripe8_7795 : Region roster8 8 7795 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_7796 : Region roster8 8 7796 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_779799 : Region roster8 8 779799 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_77979 : Region roster8 8 77979 4 := by
  apply twig (by decide) (by decide) (by decide) [779799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_779799

theorem stripe8_7797 : Region roster8 8 7797 3 := by
  apply twig (by decide) (by decide) (by decide) [77979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_77979

theorem stripe8_779899 : Region roster8 8 779899 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_77989 : Region roster8 8 77989 4 := by
  apply twig (by decide) (by decide) (by decide) [779899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_779899

theorem stripe8_7798 : Region roster8 8 7798 3 := by
  apply twig (by decide) (by decide) (by decide) [77989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_77989

theorem stripe8_77995 : Region roster8 8 77995 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_77996 : Region roster8 8 77996 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_779979 : Region roster8 8 779979 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_77997 : Region roster8 8 77997 4 := by
  apply twig (by decide) (by decide) (by decide) [779979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_779979

theorem stripe8_779989 : Region roster8 8 779989 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_77998 : Region roster8 8 77998 4 := by
  apply twig (by decide) (by decide) (by decide) [779989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_779989

theorem stripe8_779995 : Region roster8 8 779995 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_779996 : Region roster8 8 779996 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_779997 : Region roster8 8 779997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_779998 : Region roster8 8 779998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_779999 : Region roster8 8 779999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_77999 : Region roster8 8 77999 4 := by
  apply twig (by decide) (by decide) (by decide) [779995,779996,779997,779998,779999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe8_779995
  · exact stripe8_779996
  · exact stripe8_779997
  · exact stripe8_779998
  · exact stripe8_779999

theorem stripe8_7799 : Region roster8 8 7799 3 := by
  apply twig (by decide) (by decide) (by decide) [77995,77996,77997,77998,77999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe8_77995
  · exact stripe8_77996
  · exact stripe8_77997
  · exact stripe8_77998
  · exact stripe8_77999

theorem stripe8_779 : Region roster8 8 779 2 := by
  apply twig (by decide) (by decide) (by decide) [7795,7796,7797,7798,7799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe8_7795
  · exact stripe8_7796
  · exact stripe8_7797
  · exact stripe8_7798
  · exact stripe8_7799

theorem stripe8_77 : Region roster8 8 77 1 := by
  apply twig (by decide) (by decide) (by decide) [773,774,775,776,777,778,779] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe8_773
  · exact stripe8_774
  · exact stripe8_775
  · exact stripe8_776
  · exact stripe8_777
  · exact stripe8_778
  · exact stripe8_779

theorem stripe8_785 : Region roster8 8 785 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

#print axioms stripe8_785
end RecordPacking.Thin
