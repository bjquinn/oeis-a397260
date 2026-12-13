import ThinCover
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem zone11_1079 : Cover 11 1079 2 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone11_100 : Cover 11 100 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone11_101 : Cover 11 101 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone11_102 : Cover 11 102 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone11_103 : Cover 11 103 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone11_104 : Cover 11 104 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone11_105 : Cover 11 105 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone11_106 : Cover 11 106 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone11_107 : Cover 11 107 1 := by
  apply branch (by decide) (by decide) (by decide) [1079] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact zone11_1079

theorem zone11_108 : Cover 11 108 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone11_109 : Cover 11 109 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone11_10 : Cover 11 10 0 := by
  apply branch (by decide) (by decide) (by decide) [100,101,102,103,104,105,106,107,108,109] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact zone11_100
  · exact zone11_101
  · exact zone11_102
  · exact zone11_103
  · exact zone11_104
  · exact zone11_105
  · exact zone11_106
  · exact zone11_107
  · exact zone11_108
  · exact zone11_109

theorem thin11 : Matrix.Band 11 1017 8 := full_band (by decide) zone11_10
#print axioms thin11
end RecordPacking.Thin