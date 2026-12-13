import Ord6x0
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight6_5799 : Clear 6 5799 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_579 : Clear 6 579 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [5799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight6_5799

theorem tight6_57 : Clear 6 57 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [574,575,577,578,579] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact tight6_574
  · exact tight6_575
  · exact tight6_577
  · exact tight6_578
  · exact tight6_579

theorem tight6_584 : Clear 6 584 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight6_585 : Clear 6 585 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight6_586 : Clear 6 586 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight6_5878 : Clear 6 5878 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_5879 : Clear 6 5879 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_587 : Clear 6 587 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [5878,5879] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight6_5878
  · exact tight6_5879

theorem tight6_588 : Clear 6 588 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight6_5899 : Clear 6 5899 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_589 : Clear 6 589 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [5899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight6_5899

theorem tight6_58 : Clear 6 58 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [584,585,586,587,588,589] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact tight6_584
  · exact tight6_585
  · exact tight6_586
  · exact tight6_587
  · exact tight6_588
  · exact tight6_589

theorem tight6_5939 : Clear 6 5939 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_593 : Clear 6 593 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [5939] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight6_5939

theorem tight6_594 : Clear 6 594 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight6_5959 : Clear 6 5959 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_595 : Clear 6 595 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [5959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight6_5959

theorem tight6_5969 : Clear 6 5969 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_596 : Clear 6 596 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [5969] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight6_5969

#print axioms tight6_596
end RecordPacking.Matrix
