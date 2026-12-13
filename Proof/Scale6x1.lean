import Scale6x0
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe6_579 : Region roster6 6 579 2 := by
  apply twig (by decide) (by decide) (by decide) [5797,5799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe6_5797
  · exact stripe6_5799

theorem stripe6_57 : Region roster6 6 57 1 := by
  apply twig (by decide) (by decide) (by decide) [574,575,577,578,579] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe6_574
  · exact stripe6_575
  · exact stripe6_577
  · exact stripe6_578
  · exact stripe6_579

theorem stripe6_584 : Region roster6 6 584 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe6_585 : Region roster6 6 585 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe6_586 : Region roster6 6 586 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe6_5878 : Region roster6 6 5878 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_58798 : Region roster6 6 58798 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_587998 : Region roster6 6 587998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_587999 : Region roster6 6 587999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_58799 : Region roster6 6 58799 4 := by
  apply twig (by decide) (by decide) (by decide) [587998,587999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe6_587998
  · exact stripe6_587999

theorem stripe6_5879 : Region roster6 6 5879 3 := by
  apply twig (by decide) (by decide) (by decide) [58798,58799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe6_58798
  · exact stripe6_58799

theorem stripe6_587 : Region roster6 6 587 2 := by
  apply twig (by decide) (by decide) (by decide) [5878,5879] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe6_5878
  · exact stripe6_5879

theorem stripe6_588 : Region roster6 6 588 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe6_5897 : Region roster6 6 5897 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_5898 : Region roster6 6 5898 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_589999 : Region roster6 6 589999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_58999 : Region roster6 6 58999 4 := by
  apply twig (by decide) (by decide) (by decide) [589999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe6_589999

theorem stripe6_5899 : Region roster6 6 5899 3 := by
  apply twig (by decide) (by decide) (by decide) [58999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe6_58999

theorem stripe6_589 : Region roster6 6 589 2 := by
  apply twig (by decide) (by decide) (by decide) [5897,5898,5899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe6_5897
  · exact stripe6_5898
  · exact stripe6_5899

theorem stripe6_58 : Region roster6 6 58 1 := by
  apply twig (by decide) (by decide) (by decide) [584,585,586,587,588,589] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe6_584
  · exact stripe6_585
  · exact stripe6_586
  · exact stripe6_587
  · exact stripe6_588
  · exact stripe6_589

theorem stripe6_591 : Region roster6 6 591 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe6_592 : Region roster6 6 592 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe6_5939 : Region roster6 6 5939 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_593 : Region roster6 6 593 2 := by
  apply twig (by decide) (by decide) (by decide) [5939] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe6_5939

theorem stripe6_594 : Region roster6 6 594 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe6_5959 : Region roster6 6 5959 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_595 : Region roster6 6 595 2 := by
  apply twig (by decide) (by decide) (by decide) [5959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe6_5959

theorem stripe6_596999 : Region roster6 6 596999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_59699 : Region roster6 6 59699 4 := by
  apply twig (by decide) (by decide) (by decide) [596999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe6_596999

theorem stripe6_5969 : Region roster6 6 5969 3 := by
  apply twig (by decide) (by decide) (by decide) [59699] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe6_59699

theorem stripe6_596 : Region roster6 6 596 2 := by
  apply twig (by decide) (by decide) (by decide) [5969] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe6_5969

theorem stripe6_5975 : Region roster6 6 5975 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_597799 : Region roster6 6 597799 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_59779 : Region roster6 6 59779 4 := by
  apply twig (by decide) (by decide) (by decide) [597799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe6_597799

theorem stripe6_5977 : Region roster6 6 5977 3 := by
  apply twig (by decide) (by decide) (by decide) [59779] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe6_59779

theorem stripe6_5978 : Region roster6 6 5978 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_597979 : Region roster6 6 597979 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe6_59797 : Region roster6 6 59797 4 := by
  apply twig (by decide) (by decide) (by decide) [597979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe6_597979

#print axioms stripe6_59797
end RecordPacking.Thin
