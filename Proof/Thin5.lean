import ThinCover
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem zone5_467 : Cover 5 467 2 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone5_477 : Cover 5 477 2 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone5_478 : Cover 5 478 2 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone5_4799 : Cover 5 4799 3 := full_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem zone5_479 : Cover 5 479 2 := by
  apply branch (by decide) (by decide) (by decide) [4799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact zone5_4799

theorem zone5_489 : Cover 5 489 2 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone5_497 : Cover 5 497 2 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone5_498 : Cover 5 498 2 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone5_499 : Cover 5 499 2 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone5_40 : Cover 5 40 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone5_41 : Cover 5 41 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone5_42 : Cover 5 42 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone5_43 : Cover 5 43 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone5_44 : Cover 5 44 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone5_45 : Cover 5 45 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone5_46 : Cover 5 46 1 := by
  apply branch (by decide) (by decide) (by decide) [467] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact zone5_467

theorem zone5_47 : Cover 5 47 1 := by
  apply branch (by decide) (by decide) (by decide) [477,478,479] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact zone5_477
  · exact zone5_478
  · exact zone5_479

theorem zone5_48 : Cover 5 48 1 := by
  apply branch (by decide) (by decide) (by decide) [489] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact zone5_489

theorem zone5_49 : Cover 5 49 1 := by
  apply branch (by decide) (by decide) (by decide) [497,498,499] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact zone5_497
  · exact zone5_498
  · exact zone5_499

theorem zone5_4 : Cover 5 4 0 := by
  apply branch (by decide) (by decide) (by decide) [40,41,42,43,44,45,46,47,48,49] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact zone5_40
  · exact zone5_41
  · exact zone5_42
  · exact zone5_43
  · exact zone5_44
  · exact zone5_45
  · exact zone5_46
  · exact zone5_47
  · exact zone5_48
  · exact zone5_49

theorem thin5 : Matrix.Band 5 582 8 := full_band (by decide) zone5_4
#print axioms thin5
end RecordPacking.Thin