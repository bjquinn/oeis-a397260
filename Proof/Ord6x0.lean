import FoldBranch
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight6_50 : Clear 6 50 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight6_51 : Clear 6 51 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight6_52 : Clear 6 52 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight6_537 : Clear 6 537 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight6_538 : Clear 6 538 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight6_5399 : Clear 6 5399 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_539 : Clear 6 539 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [5399] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight6_5399

theorem tight6_53 : Clear 6 53 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [537,538,539] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact tight6_537
  · exact tight6_538
  · exact tight6_539

theorem tight6_549 : Clear 6 549 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight6_54 : Clear 6 54 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [549] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight6_549

theorem tight6_555 : Clear 6 555 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight6_556 : Clear 6 556 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight6_557 : Clear 6 557 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight6_558 : Clear 6 558 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight6_5599 : Clear 6 5599 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_559 : Clear 6 559 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [5599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight6_5599

theorem tight6_55 : Clear 6 55 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [555,556,557,558,559] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact tight6_555
  · exact tight6_556
  · exact tight6_557
  · exact tight6_558
  · exact tight6_559

theorem tight6_566 : Clear 6 566 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight6_567 : Clear 6 567 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight6_568 : Clear 6 568 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight6_5699 : Clear 6 5699 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_569 : Clear 6 569 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [5699] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight6_5699

theorem tight6_56 : Clear 6 56 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [566,567,568,569] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact tight6_566
  · exact tight6_567
  · exact tight6_568
  · exact tight6_569

theorem tight6_574 : Clear 6 574 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight6_5759 : Clear 6 5759 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_575 : Clear 6 575 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [5759] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight6_5759

theorem tight6_5779 : Clear 6 5779 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight6_577 : Clear 6 577 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [5779] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight6_5779

theorem tight6_578 : Clear 6 578 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

#print axioms tight6_578
end RecordPacking.Matrix
