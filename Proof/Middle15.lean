import Start15
namespace RecordPacking.Matrix
open Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
theorem row15_1469x0 : ∀ i ∈ range 3, reserved (14690+i) = true ∨ test 15 1017 (14690+i) 3 := by decide +kernel
theorem row15_1469x3 : ∀ i ∈ range 3, reserved (14693+i) = true ∨ test 15 1017 (14693+i) 3 := by decide +kernel
theorem row15_1469x6 : ∀ i ∈ range 2, reserved (14696+i) = true ∨ test 15 1017 (14696+i) 3 := by decide +kernel
theorem row15_1469x8 : ∀ i ∈ range 2, reserved (14698+i) = true ∨ test 15 1017 (14698+i) 3 := by decide +kernel
theorem row15_1469 : ∀ i ∈ range 1, staged 15 1017 (1469+i) 2 := by
  intro u hu
  rw [show u=0 by have := mem_range.mp hu; omega,add_zero]
  apply Or.inr
  intro i hi
  have := mem_range.mp hi
  by_cases h0 : i < 3
  · rw [show 1469*10+i=14690+(i-0) by omega]
    exact row15_1469x0 _ (mem_range.mpr (by omega))
  by_cases h3 : i < 6
  · rw [show 1469*10+i=14693+(i-3) by omega]
    exact row15_1469x3 _ (mem_range.mpr (by omega))
  by_cases h6 : i < 8
  · rw [show 1469*10+i=14696+(i-6) by omega]
    exact row15_1469x6 _ (mem_range.mpr (by omega))
  by_cases h8 : i < 10
  · rw [show 1469*10+i=14698+(i-8) by omega]
    exact row15_1469x8 _ (mem_range.mpr (by omega))
  omega
theorem row15_1470 : ∀ i ∈ range 1, staged 15 1017 (1470+i) 2 := by decide +kernel
theorem row15_1471 : ∀ i ∈ range 1, staged 15 1017 (1471+i) 2 := by decide +kernel
theorem row15_1472 : ∀ i ∈ range 1, staged 15 1017 (1472+i) 2 := by decide +kernel
theorem row15_1473 : ∀ i ∈ range 1, staged 15 1017 (1473+i) 2 := by decide +kernel
theorem row15_1474 : ∀ i ∈ range 1, staged 15 1017 (1474+i) 2 := by decide +kernel
theorem row15_1475x0 : ∀ i ∈ range 3, reserved (14750+i) = true ∨ test 15 1017 (14750+i) 3 := by decide +kernel
theorem row15_1475x3 : ∀ i ∈ range 3, reserved (14753+i) = true ∨ test 15 1017 (14753+i) 3 := by decide +kernel
theorem row15_1475x6 : ∀ i ∈ range 2, reserved (14756+i) = true ∨ test 15 1017 (14756+i) 3 := by decide +kernel
theorem row15_1475x8 : ∀ i ∈ range 2, reserved (14758+i) = true ∨ test 15 1017 (14758+i) 3 := by decide +kernel
theorem row15_1475 : ∀ i ∈ range 1, staged 15 1017 (1475+i) 2 := by
  intro u hu
  rw [show u=0 by have := mem_range.mp hu; omega,add_zero]
  apply Or.inr
  intro i hi
  have := mem_range.mp hi
  by_cases h0 : i < 3
  · rw [show 1475*10+i=14750+(i-0) by omega]
    exact row15_1475x0 _ (mem_range.mpr (by omega))
  by_cases h3 : i < 6
  · rw [show 1475*10+i=14753+(i-3) by omega]
    exact row15_1475x3 _ (mem_range.mpr (by omega))
  by_cases h6 : i < 8
  · rw [show 1475*10+i=14756+(i-6) by omega]
    exact row15_1475x6 _ (mem_range.mpr (by omega))
  by_cases h8 : i < 10
  · rw [show 1475*10+i=14758+(i-8) by omega]
    exact row15_1475x8 _ (mem_range.mpr (by omega))
  omega
theorem row15_1476 : ∀ i ∈ range 1, staged 15 1017 (1476+i) 2 := by decide +kernel
theorem row15_1477x0 : ∀ i ∈ range 3, reserved (14770+i) = true ∨ test 15 1017 (14770+i) 3 := by decide +kernel
theorem row15_1477x3 : ∀ i ∈ range 3, reserved (14773+i) = true ∨ test 15 1017 (14773+i) 3 := by decide +kernel
theorem row15_1477x6 : ∀ i ∈ range 2, reserved (14776+i) = true ∨ test 15 1017 (14776+i) 3 := by decide +kernel
theorem row15_1477x8 : ∀ i ∈ range 2, reserved (14778+i) = true ∨ test 15 1017 (14778+i) 3 := by decide +kernel
theorem row15_1477 : ∀ i ∈ range 1, staged 15 1017 (1477+i) 2 := by
  intro u hu
  rw [show u=0 by have := mem_range.mp hu; omega,add_zero]
  apply Or.inr
  intro i hi
  have := mem_range.mp hi
  by_cases h0 : i < 3
  · rw [show 1477*10+i=14770+(i-0) by omega]
    exact row15_1477x0 _ (mem_range.mpr (by omega))
  by_cases h3 : i < 6
  · rw [show 1477*10+i=14773+(i-3) by omega]
    exact row15_1477x3 _ (mem_range.mpr (by omega))
  by_cases h6 : i < 8
  · rw [show 1477*10+i=14776+(i-6) by omega]
    exact row15_1477x6 _ (mem_range.mpr (by omega))
  by_cases h8 : i < 10
  · rw [show 1477*10+i=14778+(i-8) by omega]
    exact row15_1477x8 _ (mem_range.mpr (by omega))
  omega
theorem row15_1478x0 : ∀ i ∈ range 3, reserved (14780+i) = true ∨ test 15 1017 (14780+i) 3 := by decide +kernel
theorem row15_1478x3 : ∀ i ∈ range 3, reserved (14783+i) = true ∨ test 15 1017 (14783+i) 3 := by decide +kernel
theorem row15_1478x6 : ∀ i ∈ range 2, reserved (14786+i) = true ∨ test 15 1017 (14786+i) 3 := by decide +kernel
theorem row15_1478x8 : ∀ i ∈ range 2, reserved (14788+i) = true ∨ test 15 1017 (14788+i) 3 := by decide +kernel
theorem row15_1478 : ∀ i ∈ range 1, staged 15 1017 (1478+i) 2 := by
  intro u hu
  rw [show u=0 by have := mem_range.mp hu; omega,add_zero]
  apply Or.inr
  intro i hi
  have := mem_range.mp hi
  by_cases h0 : i < 3
  · rw [show 1478*10+i=14780+(i-0) by omega]
    exact row15_1478x0 _ (mem_range.mpr (by omega))
  by_cases h3 : i < 6
  · rw [show 1478*10+i=14783+(i-3) by omega]
    exact row15_1478x3 _ (mem_range.mpr (by omega))
  by_cases h6 : i < 8
  · rw [show 1478*10+i=14786+(i-6) by omega]
    exact row15_1478x6 _ (mem_range.mpr (by omega))
  by_cases h8 : i < 10
  · rw [show 1478*10+i=14788+(i-8) by omega]
    exact row15_1478x8 _ (mem_range.mpr (by omega))
  omega
theorem row15_1479x0 : ∀ i ∈ range 3, reserved (14790+i) = true ∨ test 15 1017 (14790+i) 3 := by decide +kernel
theorem row15_1479x3 : ∀ i ∈ range 3, reserved (14793+i) = true ∨ test 15 1017 (14793+i) 3 := by decide +kernel
theorem row15_1479x6 : ∀ i ∈ range 2, reserved (14796+i) = true ∨ test 15 1017 (14796+i) 3 := by decide +kernel
theorem row15_1479x8 : ∀ i ∈ range 2, reserved (14798+i) = true ∨ test 15 1017 (14798+i) 3 := by decide +kernel
theorem row15_1479 : ∀ i ∈ range 1, staged 15 1017 (1479+i) 2 := by
  intro u hu
  rw [show u=0 by have := mem_range.mp hu; omega,add_zero]
  apply Or.inr
  intro i hi
  have := mem_range.mp hi
  by_cases h0 : i < 3
  · rw [show 1479*10+i=14790+(i-0) by omega]
    exact row15_1479x0 _ (mem_range.mpr (by omega))
  by_cases h3 : i < 6
  · rw [show 1479*10+i=14793+(i-3) by omega]
    exact row15_1479x3 _ (mem_range.mpr (by omega))
  by_cases h6 : i < 8
  · rw [show 1479*10+i=14796+(i-6) by omega]
    exact row15_1479x6 _ (mem_range.mpr (by omega))
  by_cases h8 : i < 10
  · rw [show 1479*10+i=14798+(i-8) by omega]
    exact row15_1479x8 _ (mem_range.mpr (by omega))
  omega
theorem row15_1480 : ∀ i ∈ range 4, staged 15 1017 (1480+i) 2 := by decide +kernel
theorem row15_1484 : ∀ i ∈ range 1, staged 15 1017 (1484+i) 2 := by decide +kernel
theorem row15_1485 : ∀ i ∈ range 1, staged 15 1017 (1485+i) 2 := by decide +kernel
theorem row15_1486 : ∀ i ∈ range 1, staged 15 1017 (1486+i) 2 := by decide +kernel
theorem row15_1487x0 : ∀ i ∈ range 3, reserved (14870+i) = true ∨ test 15 1017 (14870+i) 3 := by decide +kernel
theorem row15_1487x3 : ∀ i ∈ range 3, reserved (14873+i) = true ∨ test 15 1017 (14873+i) 3 := by decide +kernel
theorem row15_1487x6 : ∀ i ∈ range 2, reserved (14876+i) = true ∨ test 15 1017 (14876+i) 3 := by decide +kernel
theorem row15_1487x8 : ∀ i ∈ range 2, reserved (14878+i) = true ∨ test 15 1017 (14878+i) 3 := by decide +kernel
theorem row15_1487 : ∀ i ∈ range 1, staged 15 1017 (1487+i) 2 := by
  intro u hu
  rw [show u=0 by have := mem_range.mp hu; omega,add_zero]
  apply Or.inr
  intro i hi
  have := mem_range.mp hi
  by_cases h0 : i < 3
  · rw [show 1487*10+i=14870+(i-0) by omega]
    exact row15_1487x0 _ (mem_range.mpr (by omega))
  by_cases h3 : i < 6
  · rw [show 1487*10+i=14873+(i-3) by omega]
    exact row15_1487x3 _ (mem_range.mpr (by omega))
  by_cases h6 : i < 8
  · rw [show 1487*10+i=14876+(i-6) by omega]
    exact row15_1487x6 _ (mem_range.mpr (by omega))
  by_cases h8 : i < 10
  · rw [show 1487*10+i=14878+(i-8) by omega]
    exact row15_1487x8 _ (mem_range.mpr (by omega))
  omega
theorem row15_1488 : ∀ i ∈ range 1, staged 15 1017 (1488+i) 2 := by decide +kernel
theorem row15_1489 : ∀ i ∈ range 1, staged 15 1017 (1489+i) 2 := by decide +kernel
theorem row15_1490 : ∀ i ∈ range 2, staged 15 1017 (1490+i) 2 := by decide +kernel

#print axioms row15_1490
end RecordPacking.Matrix
