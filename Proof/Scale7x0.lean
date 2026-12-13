import ThinScan
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
def roster7 : Lookup :=
  [(699999,0xd010000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)]

theorem stripe7_60 : Region roster7 7 60 1 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe7_61 : Region roster7 7 61 1 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe7_62 : Region roster7 7 62 1 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe7_63 : Region roster7 7 63 1 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe7_64 : Region roster7 7 64 1 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe7_65 : Region roster7 7 65 1 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe7_669 : Region roster7 7 669 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe7_66 : Region roster7 7 66 1 := by
  apply twig (by decide) (by decide) (by decide) [669] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe7_669

theorem stripe7_677 : Region roster7 7 677 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe7_678 : Region roster7 7 678 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe7_6799 : Region roster7 7 6799 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe7_679 : Region roster7 7 679 2 := by
  apply twig (by decide) (by decide) (by decide) [6799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe7_6799

theorem stripe7_67 : Region roster7 7 67 1 := by
  apply twig (by decide) (by decide) (by decide) [677,678,679] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe7_677
  · exact stripe7_678
  · exact stripe7_679

theorem stripe7_687 : Region roster7 7 687 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe7_688 : Region roster7 7 688 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe7_6899 : Region roster7 7 6899 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe7_689 : Region roster7 7 689 2 := by
  apply twig (by decide) (by decide) (by decide) [6899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe7_6899

theorem stripe7_68 : Region roster7 7 68 1 := by
  apply twig (by decide) (by decide) (by decide) [687,688,689] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe7_687
  · exact stripe7_688
  · exact stripe7_689

theorem stripe7_695 : Region roster7 7 695 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe7_697 : Region roster7 7 697 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe7_6989 : Region roster7 7 6989 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe7_698 : Region roster7 7 698 2 := by
  apply twig (by decide) (by decide) (by decide) [6989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe7_6989

theorem stripe7_6998 : Region roster7 7 6998 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe7_699998 : Region roster7 7 699998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe7_699999 : Region roster7 7 699999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe7_69999 : Region roster7 7 69999 4 := by
  apply twig (by decide) (by decide) (by decide) [699998,699999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe7_699998
  · exact stripe7_699999

theorem stripe7_6999 : Region roster7 7 6999 3 := by
  apply twig (by decide) (by decide) (by decide) [69999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe7_69999

theorem stripe7_699 : Region roster7 7 699 2 := by
  apply twig (by decide) (by decide) (by decide) [6998,6999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe7_6998
  · exact stripe7_6999

theorem stripe7_69 : Region roster7 7 69 1 := by
  apply twig (by decide) (by decide) (by decide) [695,697,698,699] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe7_695
  · exact stripe7_697
  · exact stripe7_698
  · exact stripe7_699

theorem stripe7_6 : Region roster7 7 6 0 := by
  apply twig (by decide) (by decide) (by decide) [60,61,62,63,64,65,66,67,68,69] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe7_60
  · exact stripe7_61
  · exact stripe7_62
  · exact stripe7_63
  · exact stripe7_64
  · exact stripe7_65
  · exact stripe7_66
  · exact stripe7_67
  · exact stripe7_68
  · exact stripe7_69

#print axioms stripe7_6
end RecordPacking.Thin
