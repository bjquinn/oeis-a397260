import Scale14x4
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe14_139 : Region roster14 14 139 1 := by
  apply twig (by decide) (by decide) (by decide) [1391,1393,1394,1395,1396,1397,1398,1399] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe14_1391
  · exact stripe14_1393
  · exact stripe14_1394
  · exact stripe14_1395
  · exact stripe14_1396
  · exact stripe14_1397
  · exact stripe14_1398
  · exact stripe14_1399

theorem stripe14_13 : Region roster14 14 13 0 := by
  apply twig (by decide) (by decide) (by decide) [130,131,132,133,134,135,136,137,138,139] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe14_130
  · exact stripe14_131
  · exact stripe14_132
  · exact stripe14_133
  · exact stripe14_134
  · exact stripe14_135
  · exact stripe14_136
  · exact stripe14_137
  · exact stripe14_138
  · exact stripe14_139

#print axioms stripe14_13
end RecordPacking.Thin
