import Scale16x8
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_155975 : Region roster16 16 155975 4 := by
  apply twig (by decide) (by decide) (by decide) [1559759] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1559759

theorem stripe16_1559779 : Region roster16 16 1559779 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_155977 : Region roster16 16 155977 4 := by
  apply twig (by decide) (by decide) (by decide) [1559779] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1559779

theorem stripe16_1559795 : Region roster16 16 1559795 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1559797 : Region roster16 16 1559797 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1559799 : Region roster16 16 1559799 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_155979 : Region roster16 16 155979 4 := by
  apply twig (by decide) (by decide) (by decide) [1559795,1559797,1559799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1559795
  · exact stripe16_1559797
  · exact stripe16_1559799

theorem stripe16_15597 : Region roster16 16 15597 3 := by
  apply twig (by decide) (by decide) (by decide) [155975,155977,155979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_155975
  · exact stripe16_155977
  · exact stripe16_155979

theorem stripe16_155987 : Region roster16 16 155987 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_155989 : Region roster16 16 155989 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15598 : Region roster16 16 15598 3 := by
  apply twig (by decide) (by decide) (by decide) [155987,155989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_155987
  · exact stripe16_155989

theorem stripe16_1559919 : Region roster16 16 1559919 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_155991 : Region roster16 16 155991 4 := by
  apply twig (by decide) (by decide) (by decide) [1559919] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1559919

theorem stripe16_1559939 : Region roster16 16 1559939 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_155993 : Region roster16 16 155993 4 := by
  apply twig (by decide) (by decide) (by decide) [1559939] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1559939

#print axioms stripe16_155993
end RecordPacking.Thin
