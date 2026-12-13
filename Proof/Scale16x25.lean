import Scale16x24
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_15971 : Region roster16 16 15971 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159739 : Region roster16 16 159739 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_15973 : Region roster16 16 15973 3 := by
  apply twig (by decide) (by decide) (by decide) [159739] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_159739

theorem stripe16_15974 : Region roster16 16 15974 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159755 : Region roster16 16 159755 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1597579 : Region roster16 16 1597579 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159757 : Region roster16 16 159757 4 := by
  apply twig (by decide) (by decide) (by decide) [1597579] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1597579

theorem stripe16_1597595 : Region roster16 16 1597595 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1597597 : Region roster16 16 1597597 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1597599 : Region roster16 16 1597599 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159759 : Region roster16 16 159759 4 := by
  apply twig (by decide) (by decide) (by decide) [1597595,1597597,1597599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1597595
  · exact stripe16_1597597
  · exact stripe16_1597599

theorem stripe16_15975 : Region roster16 16 15975 3 := by
  apply twig (by decide) (by decide) (by decide) [159755,159757,159759] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_159755
  · exact stripe16_159757
  · exact stripe16_159759

theorem stripe16_15976 : Region roster16 16 15976 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1597759 : Region roster16 16 1597759 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159775 : Region roster16 16 159775 4 := by
  apply twig (by decide) (by decide) (by decide) [1597759] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1597759

theorem stripe16_1597777 : Region roster16 16 1597777 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1597779 : Region roster16 16 1597779 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe16_1597779
end RecordPacking.Thin
