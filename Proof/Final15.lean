import Middle15
namespace RecordPacking.Matrix
open Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
theorem row15_1492 : ∀ i ∈ range 1, staged 15 1017 (1492+i) 2 := by decide +kernel
theorem row15_1493x0 : ∀ i ∈ range 3, reserved (14930+i) = true ∨ test 15 1017 (14930+i) 3 := by decide +kernel
theorem row15_1493x3 : ∀ i ∈ range 3, reserved (14933+i) = true ∨ test 15 1017 (14933+i) 3 := by decide +kernel
theorem row15_1493x6 : ∀ i ∈ range 2, reserved (14936+i) = true ∨ test 15 1017 (14936+i) 3 := by decide +kernel
theorem row15_1493x8 : ∀ i ∈ range 2, reserved (14938+i) = true ∨ test 15 1017 (14938+i) 3 := by decide +kernel
theorem row15_1493 : ∀ i ∈ range 1, staged 15 1017 (1493+i) 2 := by
  intro u hu
  rw [show u=0 by have := mem_range.mp hu; omega,add_zero]
  apply Or.inr
  intro i hi
  have := mem_range.mp hi
  by_cases h0 : i < 3
  · rw [show 1493*10+i=14930+(i-0) by omega]
    exact row15_1493x0 _ (mem_range.mpr (by omega))
  by_cases h3 : i < 6
  · rw [show 1493*10+i=14933+(i-3) by omega]
    exact row15_1493x3 _ (mem_range.mpr (by omega))
  by_cases h6 : i < 8
  · rw [show 1493*10+i=14936+(i-6) by omega]
    exact row15_1493x6 _ (mem_range.mpr (by omega))
  by_cases h8 : i < 10
  · rw [show 1493*10+i=14938+(i-8) by omega]
    exact row15_1493x8 _ (mem_range.mpr (by omega))
  omega
theorem row15_1494 : ∀ i ∈ range 1, staged 15 1017 (1494+i) 2 := by decide +kernel
theorem row15_1495x0 : ∀ i ∈ range 3, reserved (14950+i) = true ∨ test 15 1017 (14950+i) 3 := by decide +kernel
theorem row15_1495x3 : ∀ i ∈ range 3, reserved (14953+i) = true ∨ test 15 1017 (14953+i) 3 := by decide +kernel
theorem row15_1495x6 : ∀ i ∈ range 2, reserved (14956+i) = true ∨ test 15 1017 (14956+i) 3 := by decide +kernel
theorem row15_1495x8 : ∀ i ∈ range 2, reserved (14958+i) = true ∨ test 15 1017 (14958+i) 3 := by decide +kernel
theorem row15_1495 : ∀ i ∈ range 1, staged 15 1017 (1495+i) 2 := by
  intro u hu
  rw [show u=0 by have := mem_range.mp hu; omega,add_zero]
  apply Or.inr
  intro i hi
  have := mem_range.mp hi
  by_cases h0 : i < 3
  · rw [show 1495*10+i=14950+(i-0) by omega]
    exact row15_1495x0 _ (mem_range.mpr (by omega))
  by_cases h3 : i < 6
  · rw [show 1495*10+i=14953+(i-3) by omega]
    exact row15_1495x3 _ (mem_range.mpr (by omega))
  by_cases h6 : i < 8
  · rw [show 1495*10+i=14956+(i-6) by omega]
    exact row15_1495x6 _ (mem_range.mpr (by omega))
  by_cases h8 : i < 10
  · rw [show 1495*10+i=14958+(i-8) by omega]
    exact row15_1495x8 _ (mem_range.mpr (by omega))
  omega
theorem row15_1496x0 : ∀ i ∈ range 3, reserved (14960+i) = true ∨ test 15 1017 (14960+i) 3 := by decide +kernel
theorem row15_1496x3 : ∀ i ∈ range 3, reserved (14963+i) = true ∨ test 15 1017 (14963+i) 3 := by decide +kernel
theorem row15_1496x6 : ∀ i ∈ range 2, reserved (14966+i) = true ∨ test 15 1017 (14966+i) 3 := by decide +kernel
theorem row15_1496x8 : ∀ i ∈ range 2, reserved (14968+i) = true ∨ test 15 1017 (14968+i) 3 := by decide +kernel
theorem row15_1496 : ∀ i ∈ range 1, staged 15 1017 (1496+i) 2 := by
  intro u hu
  rw [show u=0 by have := mem_range.mp hu; omega,add_zero]
  apply Or.inr
  intro i hi
  have := mem_range.mp hi
  by_cases h0 : i < 3
  · rw [show 1496*10+i=14960+(i-0) by omega]
    exact row15_1496x0 _ (mem_range.mpr (by omega))
  by_cases h3 : i < 6
  · rw [show 1496*10+i=14963+(i-3) by omega]
    exact row15_1496x3 _ (mem_range.mpr (by omega))
  by_cases h6 : i < 8
  · rw [show 1496*10+i=14966+(i-6) by omega]
    exact row15_1496x6 _ (mem_range.mpr (by omega))
  by_cases h8 : i < 10
  · rw [show 1496*10+i=14968+(i-8) by omega]
    exact row15_1496x8 _ (mem_range.mpr (by omega))
  omega
theorem row15_1497x0 : ∀ i ∈ range 3, reserved (14970+i) = true ∨ test 15 1017 (14970+i) 3 := by decide +kernel
theorem row15_1497x3 : ∀ i ∈ range 3, reserved (14973+i) = true ∨ test 15 1017 (14973+i) 3 := by decide +kernel
theorem row15_1497x6 : ∀ i ∈ range 2, reserved (14976+i) = true ∨ test 15 1017 (14976+i) 3 := by decide +kernel
theorem row15_1497x8 : ∀ i ∈ range 2, reserved (14978+i) = true ∨ test 15 1017 (14978+i) 3 := by decide +kernel
theorem row15_1497 : ∀ i ∈ range 1, staged 15 1017 (1497+i) 2 := by
  intro u hu
  rw [show u=0 by have := mem_range.mp hu; omega,add_zero]
  apply Or.inr
  intro i hi
  have := mem_range.mp hi
  by_cases h0 : i < 3
  · rw [show 1497*10+i=14970+(i-0) by omega]
    exact row15_1497x0 _ (mem_range.mpr (by omega))
  by_cases h3 : i < 6
  · rw [show 1497*10+i=14973+(i-3) by omega]
    exact row15_1497x3 _ (mem_range.mpr (by omega))
  by_cases h6 : i < 8
  · rw [show 1497*10+i=14976+(i-6) by omega]
    exact row15_1497x6 _ (mem_range.mpr (by omega))
  by_cases h8 : i < 10
  · rw [show 1497*10+i=14978+(i-8) by omega]
    exact row15_1497x8 _ (mem_range.mpr (by omega))
  omega
theorem row15_1498x0 : ∀ i ∈ range 3, reserved (14980+i) = true ∨ test 15 1017 (14980+i) 3 := by decide +kernel
theorem row15_1498x3 : ∀ i ∈ range 3, reserved (14983+i) = true ∨ test 15 1017 (14983+i) 3 := by decide +kernel
theorem row15_1498x6 : ∀ i ∈ range 2, reserved (14986+i) = true ∨ test 15 1017 (14986+i) 3 := by decide +kernel
theorem row15_1498x8 : ∀ i ∈ range 2, reserved (14988+i) = true ∨ test 15 1017 (14988+i) 3 := by decide +kernel
theorem row15_1498 : ∀ i ∈ range 1, staged 15 1017 (1498+i) 2 := by
  intro u hu
  rw [show u=0 by have := mem_range.mp hu; omega,add_zero]
  apply Or.inr
  intro i hi
  have := mem_range.mp hi
  by_cases h0 : i < 3
  · rw [show 1498*10+i=14980+(i-0) by omega]
    exact row15_1498x0 _ (mem_range.mpr (by omega))
  by_cases h3 : i < 6
  · rw [show 1498*10+i=14983+(i-3) by omega]
    exact row15_1498x3 _ (mem_range.mpr (by omega))
  by_cases h6 : i < 8
  · rw [show 1498*10+i=14986+(i-6) by omega]
    exact row15_1498x6 _ (mem_range.mpr (by omega))
  by_cases h8 : i < 10
  · rw [show 1498*10+i=14988+(i-8) by omega]
    exact row15_1498x8 _ (mem_range.mpr (by omega))
  omega
theorem row15_1499x0 : ∀ i ∈ range 3, reserved (14990+i) = true ∨ test 15 1017 (14990+i) 3 := by decide +kernel
theorem row15_1499x3 : ∀ i ∈ range 3, reserved (14993+i) = true ∨ test 15 1017 (14993+i) 3 := by decide +kernel
theorem row15_1499x6 : ∀ i ∈ range 2, reserved (14996+i) = true ∨ test 15 1017 (14996+i) 3 := by decide +kernel
theorem row15_1499x8 : ∀ i ∈ range 2, reserved (14998+i) = true ∨ test 15 1017 (14998+i) 3 := by decide +kernel
theorem row15_1499 : ∀ i ∈ range 1, staged 15 1017 (1499+i) 2 := by
  intro u hu
  rw [show u=0 by have := mem_range.mp hu; omega,add_zero]
  apply Or.inr
  intro i hi
  have := mem_range.mp hi
  by_cases h0 : i < 3
  · rw [show 1499*10+i=14990+(i-0) by omega]
    exact row15_1499x0 _ (mem_range.mpr (by omega))
  by_cases h3 : i < 6
  · rw [show 1499*10+i=14993+(i-3) by omega]
    exact row15_1499x3 _ (mem_range.mpr (by omega))
  by_cases h6 : i < 8
  · rw [show 1499*10+i=14996+(i-6) by omega]
    exact row15_1499x6 _ (mem_range.mpr (by omega))
  by_cases h8 : i < 10
  · rw [show 1499*10+i=14998+(i-8) by omega]
    exact row15_1499x8 _ (mem_range.mpr (by omega))
  omega


#print axioms row15_1499
end RecordPacking.Matrix
