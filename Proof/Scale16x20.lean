import Scale16x19
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_159199 : Region roster16 16 159199 4 := by
  apply twig (by decide) (by decide) (by decide) [1591995,1591999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_1591995
  · exact stripe16_1591999

theorem stripe16_15919 : Region roster16 16 15919 3 := by
  apply twig (by decide) (by decide) (by decide) [159195,159199] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_159195
  · exact stripe16_159199

theorem stripe16_1591 : Region roster16 16 1591 2 := by
  apply twig (by decide) (by decide) (by decide) [15911,15915,15917,15919] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe16_15911
  · exact stripe16_15915
  · exact stripe16_15917
  · exact stripe16_15919

theorem stripe16_1592 : Region roster16 16 1592 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_1593599 : Region roster16 16 1593599 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159359 : Region roster16 16 159359 4 := by
  apply twig (by decide) (by decide) (by decide) [1593599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1593599

theorem stripe16_15935 : Region roster16 16 15935 3 := by
  apply twig (by decide) (by decide) (by decide) [159359] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_159359

theorem stripe16_15937 : Region roster16 16 15937 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159395 : Region roster16 16 159395 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159397 : Region roster16 16 159397 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1593997 : Region roster16 16 1593997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1593999 : Region roster16 16 1593999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159399 : Region roster16 16 159399 4 := by
  apply twig (by decide) (by decide) (by decide) [1593997,1593999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_1593997
  · exact stripe16_1593999

theorem stripe16_15939 : Region roster16 16 15939 3 := by
  apply twig (by decide) (by decide) (by decide) [159395,159397,159399] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_159395
  · exact stripe16_159397
  · exact stripe16_159399

#print axioms stripe16_15939
end RecordPacking.Thin
