import MatrixSkip
namespace RecordPacking.Matrix
open Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
theorem row12_1100 : ∀ i ∈ range 10, coarse 12 1017 (1100+i) 2 := by decide +kernel
theorem row12_1110 : ∀ i ∈ range 9, coarse 12 1017 (1110+i) 2 := by decide +kernel
theorem row12_1119 : ∀ i ∈ range 1, coarse 12 1017 (1119+i) 2 := by decide +kernel
theorem row12_1120 : ∀ i ∈ range 10, coarse 12 1017 (1120+i) 2 := by decide +kernel
theorem row12_1130 : ∀ i ∈ range 9, coarse 12 1017 (1130+i) 2 := by decide +kernel
theorem row12_1139 : ∀ i ∈ range 1, coarse 12 1017 (1139+i) 2 := by decide +kernel
theorem row12_1140 : ∀ i ∈ range 10, coarse 12 1017 (1140+i) 2 := by decide +kernel
theorem row12_1150 : ∀ i ∈ range 5, coarse 12 1017 (1150+i) 2 := by decide +kernel
theorem row12_1155 : ∀ i ∈ range 1, coarse 12 1017 (1155+i) 2 := by decide +kernel
theorem row12_1156 : ∀ i ∈ range 3, coarse 12 1017 (1156+i) 2 := by decide +kernel
theorem row12_1159 : ∀ i ∈ range 1, coarse 12 1017 (1159+i) 2 := by decide +kernel
theorem row12_1160 : ∀ i ∈ range 9, coarse 12 1017 (1160+i) 2 := by decide +kernel
theorem row12_1169 : ∀ i ∈ range 1, coarse 12 1017 (1169+i) 2 := by decide +kernel
theorem row12_1170 : ∀ i ∈ range 5, coarse 12 1017 (1170+i) 2 := by decide +kernel
theorem row12_1175 : ∀ i ∈ range 1, coarse 12 1017 (1175+i) 2 := by decide +kernel
theorem row12_1176 : ∀ i ∈ range 3, coarse 12 1017 (1176+i) 2 := by decide +kernel
theorem row12_1179 : ∀ i ∈ range 1, coarse 12 1017 (1179+i) 2 := by decide +kernel
theorem row12_1180 : ∀ i ∈ range 7, coarse 12 1017 (1180+i) 2 := by decide +kernel
theorem row12_1187 : ∀ i ∈ range 1, coarse 12 1017 (1187+i) 2 := by decide +kernel
theorem row12_1188 : ∀ i ∈ range 3, coarse 12 1017 (1188+i) 2 := by decide +kernel
theorem row12_1191 : ∀ i ∈ range 1, coarse 12 1017 (1191+i) 2 := by decide +kernel
theorem row12_1192 : ∀ i ∈ range 1, coarse 12 1017 (1192+i) 2 := by decide +kernel
theorem row12_1193 : ∀ i ∈ range 1, coarse 12 1017 (1193+i) 2 := by decide +kernel
theorem row12_1194 : ∀ i ∈ range 1, coarse 12 1017 (1194+i) 2 := by decide +kernel
theorem row12_1195 : ∀ i ∈ range 1, coarse 12 1017 (1195+i) 2 := by decide +kernel
theorem row12_1196 : ∀ i ∈ range 1, coarse 12 1017 (1196+i) 2 := by decide +kernel
theorem row12_1197 : ∀ i ∈ range 1, coarse 12 1017 (1197+i) 2 := by decide +kernel
theorem row12_1198 : ∀ i ∈ range 1, coarse 12 1017 (1198+i) 2 := by decide +kernel
theorem row12_1199 : ∀ i ∈ range 1, coarse 12 1017 (1199+i) 2 := by decide +kernel

theorem row12 : ∀ i ∈ range 100, coarse 12 1017 (1100+i) 2 := by
  intro i hi
  have h := mem_range.mp hi
  by_cases h0 : i < 10
  · rw [show 1100+i=1100+(i-0) by omega]
    exact row12_1100 _ (mem_range.mpr (by omega))
  by_cases h1 : i < 19
  · rw [show 1100+i=1110+(i-10) by omega]
    exact row12_1110 _ (mem_range.mpr (by omega))
  by_cases h2 : i < 20
  · rw [show 1100+i=1119+(i-19) by omega]
    exact row12_1119 _ (mem_range.mpr (by omega))
  by_cases h3 : i < 30
  · rw [show 1100+i=1120+(i-20) by omega]
    exact row12_1120 _ (mem_range.mpr (by omega))
  by_cases h4 : i < 39
  · rw [show 1100+i=1130+(i-30) by omega]
    exact row12_1130 _ (mem_range.mpr (by omega))
  by_cases h5 : i < 40
  · rw [show 1100+i=1139+(i-39) by omega]
    exact row12_1139 _ (mem_range.mpr (by omega))
  by_cases h6 : i < 50
  · rw [show 1100+i=1140+(i-40) by omega]
    exact row12_1140 _ (mem_range.mpr (by omega))
  by_cases h7 : i < 55
  · rw [show 1100+i=1150+(i-50) by omega]
    exact row12_1150 _ (mem_range.mpr (by omega))
  by_cases h8 : i < 56
  · rw [show 1100+i=1155+(i-55) by omega]
    exact row12_1155 _ (mem_range.mpr (by omega))
  by_cases h9 : i < 59
  · rw [show 1100+i=1156+(i-56) by omega]
    exact row12_1156 _ (mem_range.mpr (by omega))
  by_cases h10 : i < 60
  · rw [show 1100+i=1159+(i-59) by omega]
    exact row12_1159 _ (mem_range.mpr (by omega))
  by_cases h11 : i < 69
  · rw [show 1100+i=1160+(i-60) by omega]
    exact row12_1160 _ (mem_range.mpr (by omega))
  by_cases h12 : i < 70
  · rw [show 1100+i=1169+(i-69) by omega]
    exact row12_1169 _ (mem_range.mpr (by omega))
  by_cases h13 : i < 75
  · rw [show 1100+i=1170+(i-70) by omega]
    exact row12_1170 _ (mem_range.mpr (by omega))
  by_cases h14 : i < 76
  · rw [show 1100+i=1175+(i-75) by omega]
    exact row12_1175 _ (mem_range.mpr (by omega))
  by_cases h15 : i < 79
  · rw [show 1100+i=1176+(i-76) by omega]
    exact row12_1176 _ (mem_range.mpr (by omega))
  by_cases h16 : i < 80
  · rw [show 1100+i=1179+(i-79) by omega]
    exact row12_1179 _ (mem_range.mpr (by omega))
  by_cases h17 : i < 87
  · rw [show 1100+i=1180+(i-80) by omega]
    exact row12_1180 _ (mem_range.mpr (by omega))
  by_cases h18 : i < 88
  · rw [show 1100+i=1187+(i-87) by omega]
    exact row12_1187 _ (mem_range.mpr (by omega))
  by_cases h19 : i < 91
  · rw [show 1100+i=1188+(i-88) by omega]
    exact row12_1188 _ (mem_range.mpr (by omega))
  by_cases h20 : i < 92
  · rw [show 1100+i=1191+(i-91) by omega]
    exact row12_1191 _ (mem_range.mpr (by omega))
  by_cases h21 : i < 93
  · rw [show 1100+i=1192+(i-92) by omega]
    exact row12_1192 _ (mem_range.mpr (by omega))
  by_cases h22 : i < 94
  · rw [show 1100+i=1193+(i-93) by omega]
    exact row12_1193 _ (mem_range.mpr (by omega))
  by_cases h23 : i < 95
  · rw [show 1100+i=1194+(i-94) by omega]
    exact row12_1194 _ (mem_range.mpr (by omega))
  by_cases h24 : i < 96
  · rw [show 1100+i=1195+(i-95) by omega]
    exact row12_1195 _ (mem_range.mpr (by omega))
  by_cases h25 : i < 97
  · rw [show 1100+i=1196+(i-96) by omega]
    exact row12_1196 _ (mem_range.mpr (by omega))
  by_cases h26 : i < 98
  · rw [show 1100+i=1197+(i-97) by omega]
    exact row12_1197 _ (mem_range.mpr (by omega))
  by_cases h27 : i < 99
  · rw [show 1100+i=1198+(i-98) by omega]
    exact row12_1198 _ (mem_range.mpr (by omega))
  by_cases h28 : i < 100
  · rw [show 1100+i=1199+(i-99) by omega]
    exact row12_1199 _ (mem_range.mpr (by omega))
  omega

#print axioms row12
end RecordPacking.Matrix