import MatrixMore
namespace RecordPacking.Matrix
open Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
theorem row15_1400 : ∀ i ∈ range 3, staged 15 1017 (1400+i) 2 := by decide +kernel
theorem row15_1403 : ∀ i ∈ range 1, staged 15 1017 (1403+i) 2 := by decide +kernel
theorem row15_1404 : ∀ i ∈ range 9, staged 15 1017 (1404+i) 2 := by decide +kernel
theorem row15_1413 : ∀ i ∈ range 9, staged 15 1017 (1413+i) 2 := by decide +kernel
theorem row15_1422 : ∀ i ∈ range 5, staged 15 1017 (1422+i) 2 := by decide +kernel
theorem row15_1427 : ∀ i ∈ range 1, staged 15 1017 (1427+i) 2 := by decide +kernel
theorem row15_1428 : ∀ i ∈ range 2, staged 15 1017 (1428+i) 2 := by decide +kernel
theorem row15_1430 : ∀ i ∈ range 1, staged 15 1017 (1430+i) 2 := by decide +kernel
theorem row15_1431 : ∀ i ∈ range 2, staged 15 1017 (1431+i) 2 := by decide +kernel
theorem row15_1433 : ∀ i ∈ range 1, staged 15 1017 (1433+i) 2 := by decide +kernel
theorem row15_1434 : ∀ i ∈ range 1, staged 15 1017 (1434+i) 2 := by decide +kernel
theorem row15_1435 : ∀ i ∈ range 1, staged 15 1017 (1435+i) 2 := by decide +kernel
theorem row15_1436 : ∀ i ∈ range 1, staged 15 1017 (1436+i) 2 := by decide +kernel
theorem row15_1437 : ∀ i ∈ range 1, staged 15 1017 (1437+i) 2 := by decide +kernel
theorem row15_1438 : ∀ i ∈ range 1, staged 15 1017 (1438+i) 2 := by decide +kernel
theorem row15_1439x0 : ∀ i ∈ range 3, reserved (14390+i) = true ∨ test 15 1017 (14390+i) 3 := by decide +kernel
theorem row15_1439x3 : ∀ i ∈ range 3, reserved (14393+i) = true ∨ test 15 1017 (14393+i) 3 := by decide +kernel
theorem row15_1439x6 : ∀ i ∈ range 2, reserved (14396+i) = true ∨ test 15 1017 (14396+i) 3 := by decide +kernel
theorem row15_1439x8 : ∀ i ∈ range 2, reserved (14398+i) = true ∨ test 15 1017 (14398+i) 3 := by decide +kernel
theorem row15_1439 : ∀ i ∈ range 1, staged 15 1017 (1439+i) 2 := by
  intro u hu
  rw [show u=0 by have := mem_range.mp hu; omega,add_zero]
  apply Or.inr
  intro i hi
  have := mem_range.mp hi
  by_cases h0 : i < 3
  · rw [show 1439*10+i=14390+(i-0) by omega]
    exact row15_1439x0 _ (mem_range.mpr (by omega))
  by_cases h3 : i < 6
  · rw [show 1439*10+i=14393+(i-3) by omega]
    exact row15_1439x3 _ (mem_range.mpr (by omega))
  by_cases h6 : i < 8
  · rw [show 1439*10+i=14396+(i-6) by omega]
    exact row15_1439x6 _ (mem_range.mpr (by omega))
  by_cases h8 : i < 10
  · rw [show 1439*10+i=14398+(i-8) by omega]
    exact row15_1439x8 _ (mem_range.mpr (by omega))
  omega
theorem row15_1440 : ∀ i ∈ range 9, staged 15 1017 (1440+i) 2 := by decide +kernel
theorem row15_1449 : ∀ i ∈ range 6, staged 15 1017 (1449+i) 2 := by decide +kernel
theorem row15_1455 : ∀ i ∈ range 1, staged 15 1017 (1455+i) 2 := by decide +kernel
theorem row15_1456 : ∀ i ∈ range 1, staged 15 1017 (1456+i) 2 := by decide +kernel
theorem row15_1457 : ∀ i ∈ range 1, staged 15 1017 (1457+i) 2 := by decide +kernel
theorem row15_1458 : ∀ i ∈ range 1, staged 15 1017 (1458+i) 2 := by decide +kernel
theorem row15_1459 : ∀ i ∈ range 1, staged 15 1017 (1459+i) 2 := by decide +kernel
theorem row15_1460 : ∀ i ∈ range 3, staged 15 1017 (1460+i) 2 := by decide +kernel
theorem row15_1463 : ∀ i ∈ range 1, staged 15 1017 (1463+i) 2 := by decide +kernel
theorem row15_1464 : ∀ i ∈ range 1, staged 15 1017 (1464+i) 2 := by decide +kernel
theorem row15_1465 : ∀ i ∈ range 1, staged 15 1017 (1465+i) 2 := by decide +kernel
theorem row15_1466 : ∀ i ∈ range 1, staged 15 1017 (1466+i) 2 := by decide +kernel
theorem row15_1467 : ∀ i ∈ range 1, staged 15 1017 (1467+i) 2 := by decide +kernel
theorem row15_1468 : ∀ i ∈ range 1, staged 15 1017 (1468+i) 2 := by decide +kernel

#print axioms row15_1468
end RecordPacking.Matrix
