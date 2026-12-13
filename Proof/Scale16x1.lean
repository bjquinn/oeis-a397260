import Scale16x0
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_15159 : Region roster16 16 15159 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1515 : Region roster16 16 1515 2 := by
  apply twig (by decide) (by decide) (by decide) [15155,15159] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_15155
  · exact stripe16_15159

theorem stripe16_1516 : Region roster16 16 1516 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_15177 : Region roster16 16 15177 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15179 : Region roster16 16 15179 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1517 : Region roster16 16 1517 2 := by
  apply twig (by decide) (by decide) (by decide) [15177,15179] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_15177
  · exact stripe16_15179

theorem stripe16_1518 : Region roster16 16 1518 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_15191 : Region roster16 16 15191 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_151959 : Region roster16 16 151959 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15195 : Region roster16 16 15195 3 := by
  apply twig (by decide) (by decide) (by decide) [151959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_151959

theorem stripe16_15197 : Region roster16 16 15197 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15198 : Region roster16 16 15198 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1519959 : Region roster16 16 1519959 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_151995 : Region roster16 16 151995 4 := by
  apply twig (by decide) (by decide) (by decide) [1519959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1519959

theorem stripe16_151997 : Region roster16 16 151997 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1519995 : Region roster16 16 1519995 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe16_1519995
end RecordPacking.Thin
