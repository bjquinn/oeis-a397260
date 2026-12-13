import Ord6x3
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight6_59999 : Clear 6 59999 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [599997,599998,599999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight6_599997
  · exact tight6_599998
  · exact tight6_599999

theorem tight6_5999 : Clear 6 5999 3 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [59996,59997,59998,59999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact tight6_59996
  · exact tight6_59997
  · exact tight6_59998
  · exact tight6_59999

theorem tight6_599 : Clear 6 599 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [5995,5996,5997,5998,5999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact tight6_5995
  · exact tight6_5996
  · exact tight6_5997
  · exact tight6_5998
  · exact tight6_5999

theorem tight6_59 : Clear 6 59 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [593,594,595,596,597,598,599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tight6_593
  · exact tight6_594
  · exact tight6_595
  · exact tight6_596
  · exact tight6_597
  · exact tight6_598
  · exact tight6_599

theorem tight6_5 : Clear 6 5 0 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [50,51,52,53,54,55,56,57,58,59] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tight6_50
  · exact tight6_51
  · exact tight6_52
  · exact tight6_53
  · exact tight6_54
  · exact tight6_55
  · exact tight6_56
  · exact tight6_57
  · exact tight6_58
  · exact tight6_59

theorem ordinary6 : Link.Row 6 := full_row tight6_5
#print axioms ordinary6
end RecordPacking.Matrix
