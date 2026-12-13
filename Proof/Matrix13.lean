import MatrixCheck
namespace RecordPacking.Matrix
open Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
theorem row13_1200 : ∀ i ∈ range 10, two 13 1017 (1200+i) 2 := by decide +kernel
theorem row13_1210 : ∀ i ∈ range 10, two 13 1017 (1210+i) 2 := by decide +kernel
theorem row13_1220 : ∀ i ∈ range 10, two 13 1017 (1220+i) 2 := by decide +kernel
theorem row13_1230 : ∀ i ∈ range 10, two 13 1017 (1230+i) 2 := by decide +kernel
theorem row13_1240 : ∀ i ∈ range 10, two 13 1017 (1240+i) 2 := by decide +kernel
theorem row13_1250 : ∀ i ∈ range 10, two 13 1017 (1250+i) 2 := by decide +kernel
theorem row13_1260 : ∀ i ∈ range 10, two 13 1017 (1260+i) 2 := by decide +kernel
theorem row13_1270 : ∀ i ∈ range 10, two 13 1017 (1270+i) 2 := by decide +kernel
theorem row13_1280 : ∀ i ∈ range 10, two 13 1017 (1280+i) 2 := by decide +kernel
theorem row13_1290 : ∀ i ∈ range 10, two 13 1017 (1290+i) 2 := by decide +kernel

theorem row13 : ∀ i ∈ range 100, two 13 1017 (1200+i) 2 := by
  intro i hi
  have h := mem_range.mp hi
  by_cases h0 : i < 10
  · rw [show 1200+i=1200+(i-0) by omega]
    exact row13_1200 _ (mem_range.mpr (by omega))
  by_cases h1 : i < 20
  · rw [show 1200+i=1210+(i-10) by omega]
    exact row13_1210 _ (mem_range.mpr (by omega))
  by_cases h2 : i < 30
  · rw [show 1200+i=1220+(i-20) by omega]
    exact row13_1220 _ (mem_range.mpr (by omega))
  by_cases h3 : i < 40
  · rw [show 1200+i=1230+(i-30) by omega]
    exact row13_1230 _ (mem_range.mpr (by omega))
  by_cases h4 : i < 50
  · rw [show 1200+i=1240+(i-40) by omega]
    exact row13_1240 _ (mem_range.mpr (by omega))
  by_cases h5 : i < 60
  · rw [show 1200+i=1250+(i-50) by omega]
    exact row13_1250 _ (mem_range.mpr (by omega))
  by_cases h6 : i < 70
  · rw [show 1200+i=1260+(i-60) by omega]
    exact row13_1260 _ (mem_range.mpr (by omega))
  by_cases h7 : i < 80
  · rw [show 1200+i=1270+(i-70) by omega]
    exact row13_1270 _ (mem_range.mpr (by omega))
  by_cases h8 : i < 90
  · rw [show 1200+i=1280+(i-80) by omega]
    exact row13_1280 _ (mem_range.mpr (by omega))
  by_cases h9 : i < 100
  · rw [show 1200+i=1290+(i-90) by omega]
    exact row13_1290 _ (mem_range.mpr (by omega))
  omega

#print axioms row13
end RecordPacking.Matrix