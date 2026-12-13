import ThinScan
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
def roster12 : Lookup :=
  [(1199997,0x10000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
   (1199998,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
   (1199999,0x1510010000010000000000000000000000000000000000000000000100000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)]

theorem stripe12_110 : Region roster12 12 110 1 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe12_1115 : Region roster12 12 1115 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe12_1119 : Region roster12 12 1119 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe12_111 : Region roster12 12 111 1 := by
  apply twig (by decide) (by decide) (by decide) [1115,1119] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe12_1115
  · exact stripe12_1119

theorem stripe12_112 : Region roster12 12 112 1 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe12_1139 : Region roster12 12 1139 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe12_113 : Region roster12 12 113 1 := by
  apply twig (by decide) (by decide) (by decide) [1139] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe12_1139

theorem stripe12_114 : Region roster12 12 114 1 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe12_1151 : Region roster12 12 1151 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe12_1155 : Region roster12 12 1155 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe12_1157 : Region roster12 12 1157 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe12_1159 : Region roster12 12 1159 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe12_115 : Region roster12 12 115 1 := by
  apply twig (by decide) (by decide) (by decide) [1151,1155,1157,1159] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe12_1151
  · exact stripe12_1155
  · exact stripe12_1157
  · exact stripe12_1159

theorem stripe12_1169 : Region roster12 12 1169 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe12_116 : Region roster12 12 116 1 := by
  apply twig (by decide) (by decide) (by decide) [1169] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe12_1169

theorem stripe12_1175 : Region roster12 12 1175 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe12_1177 : Region roster12 12 1177 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe12_1179 : Region roster12 12 1179 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe12_117 : Region roster12 12 117 1 := by
  apply twig (by decide) (by decide) (by decide) [1175,1177,1179] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe12_1175
  · exact stripe12_1177
  · exact stripe12_1179

theorem stripe12_1187 : Region roster12 12 1187 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe12_1189 : Region roster12 12 1189 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe12_118 : Region roster12 12 118 1 := by
  apply twig (by decide) (by decide) (by decide) [1187,1189] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe12_1187
  · exact stripe12_1189

theorem stripe12_1191 : Region roster12 12 1191 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe12_1193 : Region roster12 12 1193 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe12_11959 : Region roster12 12 11959 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe12_1195 : Region roster12 12 1195 2 := by
  apply twig (by decide) (by decide) (by decide) [11959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe12_11959

theorem stripe12_1196 : Region roster12 12 1196 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe12_1197 : Region roster12 12 1197 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe12_1198 : Region roster12 12 1198 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe12_11995 : Region roster12 12 11995 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe12_11997 : Region roster12 12 11997 3 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

#print axioms stripe12_11997
end RecordPacking.Thin
