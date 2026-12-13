import ThinCover
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem zone13_1259 : Cover 13 1259 2 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone13_1279 : Cover 13 1279 2 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone13_1297 : Cover 13 1297 2 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone13_1299 : Cover 13 1299 2 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone13_120 : Cover 13 120 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone13_121 : Cover 13 121 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone13_122 : Cover 13 122 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone13_123 : Cover 13 123 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone13_124 : Cover 13 124 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone13_125 : Cover 13 125 1 := by
  apply branch (by decide) (by decide) (by decide) [1259] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact zone13_1259

theorem zone13_126 : Cover 13 126 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone13_127 : Cover 13 127 1 := by
  apply branch (by decide) (by decide) (by decide) [1279] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact zone13_1279

theorem zone13_128 : Cover 13 128 1 := by
  apply branch (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem zone13_129 : Cover 13 129 1 := by
  apply branch (by decide) (by decide) (by decide) [1297,1299] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact zone13_1297
  · exact zone13_1299

theorem zone13_12 : Cover 13 12 0 := by
  apply branch (by decide) (by decide) (by decide) [120,121,122,123,124,125,126,127,128,129] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact zone13_120
  · exact zone13_121
  · exact zone13_122
  · exact zone13_123
  · exact zone13_124
  · exact zone13_125
  · exact zone13_126
  · exact zone13_127
  · exact zone13_128
  · exact zone13_129

theorem thin13 : Matrix.Band 13 1017 8 := full_band (by decide) zone13_12
#print axioms thin13
end RecordPacking.Thin