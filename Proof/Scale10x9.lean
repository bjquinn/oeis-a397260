import Scale10x8
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe10_99899 : Region roster10 10 99899 4 := by
  apply twig (by decide) (by decide) (by decide) [998997,998998,998999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe10_998997
  · exact stripe10_998998
  · exact stripe10_998999

theorem stripe10_9989 : Region roster10 10 9989 3 := by
  apply twig (by decide) (by decide) (by decide) [99896,99897,99898,99899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe10_99896
  · exact stripe10_99897
  · exact stripe10_99898
  · exact stripe10_99899

theorem stripe10_998 : Region roster10 10 998 2 := by
  apply twig (by decide) (by decide) (by decide) [9986,9987,9988,9989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe10_9986
  · exact stripe10_9987
  · exact stripe10_9988
  · exact stripe10_9989

theorem stripe10_9993 : Region roster10 10 9993 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_9994 : Region roster10 10 9994 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99955 : Region roster10 10 99955 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_999579 : Region roster10 10 999579 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99957 : Region roster10 10 99957 4 := by
  apply twig (by decide) (by decide) (by decide) [999579] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_999579

theorem stripe10_99958 : Region roster10 10 99958 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_999595 : Region roster10 10 999595 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_999597 : Region roster10 10 999597 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_999598 : Region roster10 10 999598 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_999599 : Region roster10 10 999599 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99959 : Region roster10 10 99959 4 := by
  apply twig (by decide) (by decide) (by decide) [999595,999597,999598,999599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe10_999595
  · exact stripe10_999597
  · exact stripe10_999598
  · exact stripe10_999599

theorem stripe10_9995 : Region roster10 10 9995 3 := by
  apply twig (by decide) (by decide) (by decide) [99955,99957,99958,99959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe10_99955
  · exact stripe10_99957
  · exact stripe10_99958
  · exact stripe10_99959

theorem stripe10_999699 : Region roster10 10 999699 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99969 : Region roster10 10 99969 4 := by
  apply twig (by decide) (by decide) (by decide) [999699] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_999699

theorem stripe10_9996 : Region roster10 10 9996 3 := by
  apply twig (by decide) (by decide) (by decide) [99969] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_99969

theorem stripe10_999759 : Region roster10 10 999759 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99975 : Region roster10 10 99975 4 := by
  apply twig (by decide) (by decide) (by decide) [999759] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_999759

theorem stripe10_999777 : Region roster10 10 999777 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_999779 : Region roster10 10 999779 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99977 : Region roster10 10 99977 4 := by
  apply twig (by decide) (by decide) (by decide) [999777,999779] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe10_999777
  · exact stripe10_999779

theorem stripe10_999789 : Region roster10 10 999789 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_99978 : Region roster10 10 99978 4 := by
  apply twig (by decide) (by decide) (by decide) [999789] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe10_999789

theorem stripe10_999795 : Region roster10 10 999795 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_999797 : Region roster10 10 999797 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe10_999798 : Region roster10 10 999798 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe10_999798
end RecordPacking.Thin
