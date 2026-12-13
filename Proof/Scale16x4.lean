import Scale16x3
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_1539999 : Region roster16 16 1539999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_153999 : Region roster16 16 153999 4 := by
  apply twig (by decide) (by decide) (by decide) [1539995,1539997,1539999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1539995
  · exact stripe16_1539997
  · exact stripe16_1539999

theorem stripe16_15399 : Region roster16 16 15399 3 := by
  apply twig (by decide) (by decide) (by decide) [153995,153997,153999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_153995
  · exact stripe16_153997
  · exact stripe16_153999

theorem stripe16_1539 : Region roster16 16 1539 2 := by
  apply twig (by decide) (by decide) (by decide) [15395,15397,15399] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_15395
  · exact stripe16_15397
  · exact stripe16_15399

theorem stripe16_153 : Region roster16 16 153 1 := by
  apply twig (by decide) (by decide) (by decide) [1531,1532,1533,1534,1535,1536,1537,1538,1539] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe16_1531
  · exact stripe16_1532
  · exact stripe16_1533
  · exact stripe16_1534
  · exact stripe16_1535
  · exact stripe16_1536
  · exact stripe16_1537
  · exact stripe16_1538
  · exact stripe16_1539

theorem stripe16_1543 : Region roster16 16 1543 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_1544 : Region roster16 16 1544 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_1545 : Region roster16 16 1545 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_1546 : Region roster16 16 1546 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_15479 : Region roster16 16 15479 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1547 : Region roster16 16 1547 2 := by
  apply twig (by decide) (by decide) (by decide) [15479] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_15479

theorem stripe16_1548 : Region roster16 16 1548 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe16_15499 : Region roster16 16 15499 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1549 : Region roster16 16 1549 2 := by
  apply twig (by decide) (by decide) (by decide) [15499] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_15499

theorem stripe16_154 : Region roster16 16 154 1 := by
  apply twig (by decide) (by decide) (by decide) [1543,1544,1545,1546,1547,1548,1549] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe16_1543
  · exact stripe16_1544
  · exact stripe16_1545
  · exact stripe16_1546
  · exact stripe16_1547
  · exact stripe16_1548
  · exact stripe16_1549

#print axioms stripe16_154
end RecordPacking.Thin
