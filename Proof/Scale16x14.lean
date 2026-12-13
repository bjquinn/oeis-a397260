import Scale16x13
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_1577977 : Region roster16 16 1577977 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1577979 : Region roster16 16 1577979 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_157797 : Region roster16 16 157797 4 := by
  apply twig (by decide) (by decide) (by decide) [1577977,1577979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_1577977
  · exact stripe16_1577979

theorem stripe16_1577995 : Region roster16 16 1577995 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1577997 : Region roster16 16 1577997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1577999 : Region roster16 16 1577999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_157799 : Region roster16 16 157799 4 := by
  apply twig (by decide) (by decide) (by decide) [1577995,1577997,1577999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1577995
  · exact stripe16_1577997
  · exact stripe16_1577999

theorem stripe16_15779 : Region roster16 16 15779 3 := by
  apply twig (by decide) (by decide) (by decide) [157795,157797,157799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_157795
  · exact stripe16_157797
  · exact stripe16_157799

theorem stripe16_1577 : Region roster16 16 1577 2 := by
  apply twig (by decide) (by decide) (by decide) [15773,15775,15777,15778,15779] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe16_15773
  · exact stripe16_15775
  · exact stripe16_15777
  · exact stripe16_15778
  · exact stripe16_15779

theorem stripe16_15787 : Region roster16 16 15787 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_157899 : Region roster16 16 157899 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15789 : Region roster16 16 15789 3 := by
  apply twig (by decide) (by decide) (by decide) [157899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_157899

theorem stripe16_1578 : Region roster16 16 1578 2 := by
  apply twig (by decide) (by decide) (by decide) [15787,15789] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_15787
  · exact stripe16_15789

theorem stripe16_15791 : Region roster16 16 15791 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15793 : Region roster16 16 15793 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_157955 : Region roster16 16 157955 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_157957 : Region roster16 16 157957 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe16_157957
end RecordPacking.Thin
