import Scale16x14
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_1579595 : Region roster16 16 1579595 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1579597 : Region roster16 16 1579597 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1579599 : Region roster16 16 1579599 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_157959 : Region roster16 16 157959 4 := by
  apply twig (by decide) (by decide) (by decide) [1579595,1579597,1579599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1579595
  · exact stripe16_1579597
  · exact stripe16_1579599

theorem stripe16_15795 : Region roster16 16 15795 3 := by
  apply twig (by decide) (by decide) (by decide) [157955,157957,157959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_157955
  · exact stripe16_157957
  · exact stripe16_157959

theorem stripe16_1579759 : Region roster16 16 1579759 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_157975 : Region roster16 16 157975 4 := by
  apply twig (by decide) (by decide) (by decide) [1579759] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1579759

theorem stripe16_1579779 : Region roster16 16 1579779 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_157977 : Region roster16 16 157977 4 := by
  apply twig (by decide) (by decide) (by decide) [1579779] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1579779

theorem stripe16_1579795 : Region roster16 16 1579795 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1579797 : Region roster16 16 1579797 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1579799 : Region roster16 16 1579799 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_157979 : Region roster16 16 157979 4 := by
  apply twig (by decide) (by decide) (by decide) [1579795,1579797,1579799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1579795
  · exact stripe16_1579797
  · exact stripe16_1579799

theorem stripe16_15797 : Region roster16 16 15797 3 := by
  apply twig (by decide) (by decide) (by decide) [157975,157977,157979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_157975
  · exact stripe16_157977
  · exact stripe16_157979

theorem stripe16_157989 : Region roster16 16 157989 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15798 : Region roster16 16 15798 3 := by
  apply twig (by decide) (by decide) (by decide) [157989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_157989

#print axioms stripe16_15798
end RecordPacking.Thin
