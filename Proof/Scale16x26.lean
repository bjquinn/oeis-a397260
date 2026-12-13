import Scale16x25
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_159777 : Region roster16 16 159777 4 := by
  apply twig (by decide) (by decide) (by decide) [1597777,1597779] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_1597777
  · exact stripe16_1597779

theorem stripe16_1597795 : Region roster16 16 1597795 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1597797 : Region roster16 16 1597797 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1597799 : Region roster16 16 1597799 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159779 : Region roster16 16 159779 4 := by
  apply twig (by decide) (by decide) (by decide) [1597795,1597797,1597799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1597795
  · exact stripe16_1597797
  · exact stripe16_1597799

theorem stripe16_15977 : Region roster16 16 15977 3 := by
  apply twig (by decide) (by decide) (by decide) [159775,159777,159779] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_159775
  · exact stripe16_159777
  · exact stripe16_159779

theorem stripe16_159789 : Region roster16 16 159789 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15978 : Region roster16 16 15978 3 := by
  apply twig (by decide) (by decide) (by decide) [159789] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_159789

theorem stripe16_159791 : Region roster16 16 159791 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159793 : Region roster16 16 159793 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1597955 : Region roster16 16 1597955 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1597957 : Region roster16 16 1597957 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1597959 : Region roster16 16 1597959 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159795 : Region roster16 16 159795 4 := by
  apply twig (by decide) (by decide) (by decide) [1597955,1597957,1597959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1597955
  · exact stripe16_1597957
  · exact stripe16_1597959

theorem stripe16_1597975 : Region roster16 16 1597975 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1597977 : Region roster16 16 1597977 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe16_1597977
end RecordPacking.Thin
