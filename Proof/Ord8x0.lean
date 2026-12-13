import FoldBranch
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight8_70 : Clear 8 70 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight8_719 : Clear 8 719 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight8_71 : Clear 8 71 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [719] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight8_719

theorem tight8_72 : Clear 8 72 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight8_739 : Clear 8 739 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight8_73 : Clear 8 73 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [739] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight8_739

theorem tight8_747 : Clear 8 747 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight8_749 : Clear 8 749 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight8_74 : Clear 8 74 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [747,749] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact tight8_747
  · exact tight8_749

theorem tight8_755 : Clear 8 755 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight8_757 : Clear 8 757 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight8_758 : Clear 8 758 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight8_7599 : Clear 8 7599 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_759 : Clear 8 759 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [7599] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight8_7599

theorem tight8_75 : Clear 8 75 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [755,757,758,759] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact tight8_755
  · exact tight8_757
  · exact tight8_758
  · exact tight8_759

theorem tight8_766 : Clear 8 766 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight8_767 : Clear 8 767 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight8_768 : Clear 8 768 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight8_7699 : Clear 8 7699 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_769 : Clear 8 769 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [7699] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight8_7699

theorem tight8_76 : Clear 8 76 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [766,767,768,769] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact tight8_766
  · exact tight8_767
  · exact tight8_768
  · exact tight8_769

theorem tight8_773 : Clear 8 773 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight8_774 : Clear 8 774 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight8_7759 : Clear 8 7759 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_775 : Clear 8 775 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [7759] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight8_7759

theorem tight8_776 : Clear 8 776 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem tight8_7779 : Clear 8 7779 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight8_777 : Clear 8 777 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [7779] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact tight8_7779

theorem tight8_7789 : Clear 8 7789 3 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms tight8_7789
end RecordPacking.Matrix
