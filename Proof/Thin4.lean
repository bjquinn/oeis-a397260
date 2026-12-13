import ThinCover
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem zone4_399 : Cover 4 399 2 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone4_30 : Cover 4 30 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone4_31 : Cover 4 31 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone4_32 : Cover 4 32 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone4_33 : Cover 4 33 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone4_34 : Cover 4 34 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone4_35 : Cover 4 35 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone4_36 : Cover 4 36 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone4_37 : Cover 4 37 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone4_38 : Cover 4 38 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone4_39 : Cover 4 39 1 := by
  apply branch (by decide) (by decide) (by decide) [399] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact zone4_399

theorem zone4_3 : Cover 4 3 0 := by
  apply branch (by decide) (by decide) (by decide) [30,31,32,33,34,35,36,37,38,39] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact zone4_30
  · exact zone4_31
  · exact zone4_32
  · exact zone4_33
  · exact zone4_34
  · exact zone4_35
  · exact zone4_36
  · exact zone4_37
  · exact zone4_38
  · exact zone4_39

theorem thin4 : Matrix.Band 4 582 8 := full_band (by decide) zone4_3
#print axioms thin4
end RecordPacking.Thin