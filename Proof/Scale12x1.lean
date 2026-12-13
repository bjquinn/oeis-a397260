import Scale12x0
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe12_119995 : Region roster12 12 119995 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe12_119997 : Region roster12 12 119997 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe12_1199995 : Region roster12 12 1199995 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe12_1199997 : Region roster12 12 1199997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe12_1199998 : Region roster12 12 1199998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe12_1199999 : Region roster12 12 1199999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe12_119999 : Region roster12 12 119999 4 := by
  apply twig (by decide) (by decide) (by decide) [1199995,1199997,1199998,1199999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe12_1199995
  · exact stripe12_1199997
  · exact stripe12_1199998
  · exact stripe12_1199999

theorem stripe12_11999 : Region roster12 12 11999 3 := by
  apply twig (by decide) (by decide) (by decide) [119995,119997,119999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe12_119995
  · exact stripe12_119997
  · exact stripe12_119999

theorem stripe12_1199 : Region roster12 12 1199 2 := by
  apply twig (by decide) (by decide) (by decide) [11995,11997,11999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe12_11995
  · exact stripe12_11997
  · exact stripe12_11999

theorem stripe12_119 : Region roster12 12 119 1 := by
  apply twig (by decide) (by decide) (by decide) [1191,1193,1195,1196,1197,1198,1199] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe12_1191
  · exact stripe12_1193
  · exact stripe12_1195
  · exact stripe12_1196
  · exact stripe12_1197
  · exact stripe12_1198
  · exact stripe12_1199

theorem stripe12_11 : Region roster12 12 11 0 := by
  apply twig (by decide) (by decide) (by decide) [110,111,112,113,114,115,116,117,118,119] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe12_110
  · exact stripe12_111
  · exact stripe12_112
  · exact stripe12_113
  · exact stripe12_114
  · exact stripe12_115
  · exact stripe12_116
  · exact stripe12_117
  · exact stripe12_118
  · exact stripe12_119

#print axioms stripe12_11
end RecordPacking.Thin
