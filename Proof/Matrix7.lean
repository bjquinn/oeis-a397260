import MatrixSkip
namespace RecordPacking.Matrix
open Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
theorem row7_600 : ∀ i ∈ range 10, coarse 7 747 (600+i) 2 := by decide +kernel
theorem row7_610 : ∀ i ∈ range 10, coarse 7 747 (610+i) 2 := by decide +kernel
theorem row7_620 : ∀ i ∈ range 10, coarse 7 747 (620+i) 2 := by decide +kernel
theorem row7_630 : ∀ i ∈ range 10, coarse 7 747 (630+i) 2 := by decide +kernel
theorem row7_640 : ∀ i ∈ range 10, coarse 7 747 (640+i) 2 := by decide +kernel
theorem row7_650 : ∀ i ∈ range 10, coarse 7 747 (650+i) 2 := by decide +kernel
theorem row7_660 : ∀ i ∈ range 9, coarse 7 747 (660+i) 2 := by decide +kernel
theorem row7_669 : ∀ i ∈ range 1, coarse 7 747 (669+i) 2 := by decide +kernel
theorem row7_670 : ∀ i ∈ range 7, coarse 7 747 (670+i) 2 := by decide +kernel
theorem row7_677 : ∀ i ∈ range 1, coarse 7 747 (677+i) 2 := by decide +kernel
theorem row7_678 : ∀ i ∈ range 1, coarse 7 747 (678+i) 2 := by decide +kernel
theorem row7_679 : ∀ i ∈ range 1, coarse 7 747 (679+i) 2 := by decide +kernel
theorem row7_680 : ∀ i ∈ range 7, coarse 7 747 (680+i) 2 := by decide +kernel
theorem row7_687 : ∀ i ∈ range 1, coarse 7 747 (687+i) 2 := by decide +kernel
theorem row7_688 : ∀ i ∈ range 1, coarse 7 747 (688+i) 2 := by decide +kernel
theorem row7_689 : ∀ i ∈ range 1, coarse 7 747 (689+i) 2 := by decide +kernel
theorem row7_690 : ∀ i ∈ range 5, coarse 7 747 (690+i) 2 := by decide +kernel
theorem row7_695 : ∀ i ∈ range 1, coarse 7 747 (695+i) 2 := by decide +kernel
theorem row7_696 : ∀ i ∈ range 1, coarse 7 747 (696+i) 2 := by decide +kernel
theorem row7_697 : ∀ i ∈ range 1, coarse 7 747 (697+i) 2 := by decide +kernel
theorem row7_698 : ∀ i ∈ range 1, coarse 7 747 (698+i) 2 := by decide +kernel
theorem row7_699 : ∀ i ∈ range 1, coarse 7 747 (699+i) 2 := by decide +kernel

theorem row7 : ∀ i ∈ range 100, coarse 7 747 (600+i) 2 := by
  intro i hi
  have h := mem_range.mp hi
  by_cases h0 : i < 10
  · rw [show 600+i=600+(i-0) by omega]
    exact row7_600 _ (mem_range.mpr (by omega))
  by_cases h1 : i < 20
  · rw [show 600+i=610+(i-10) by omega]
    exact row7_610 _ (mem_range.mpr (by omega))
  by_cases h2 : i < 30
  · rw [show 600+i=620+(i-20) by omega]
    exact row7_620 _ (mem_range.mpr (by omega))
  by_cases h3 : i < 40
  · rw [show 600+i=630+(i-30) by omega]
    exact row7_630 _ (mem_range.mpr (by omega))
  by_cases h4 : i < 50
  · rw [show 600+i=640+(i-40) by omega]
    exact row7_640 _ (mem_range.mpr (by omega))
  by_cases h5 : i < 60
  · rw [show 600+i=650+(i-50) by omega]
    exact row7_650 _ (mem_range.mpr (by omega))
  by_cases h6 : i < 69
  · rw [show 600+i=660+(i-60) by omega]
    exact row7_660 _ (mem_range.mpr (by omega))
  by_cases h7 : i < 70
  · rw [show 600+i=669+(i-69) by omega]
    exact row7_669 _ (mem_range.mpr (by omega))
  by_cases h8 : i < 77
  · rw [show 600+i=670+(i-70) by omega]
    exact row7_670 _ (mem_range.mpr (by omega))
  by_cases h9 : i < 78
  · rw [show 600+i=677+(i-77) by omega]
    exact row7_677 _ (mem_range.mpr (by omega))
  by_cases h10 : i < 79
  · rw [show 600+i=678+(i-78) by omega]
    exact row7_678 _ (mem_range.mpr (by omega))
  by_cases h11 : i < 80
  · rw [show 600+i=679+(i-79) by omega]
    exact row7_679 _ (mem_range.mpr (by omega))
  by_cases h12 : i < 87
  · rw [show 600+i=680+(i-80) by omega]
    exact row7_680 _ (mem_range.mpr (by omega))
  by_cases h13 : i < 88
  · rw [show 600+i=687+(i-87) by omega]
    exact row7_687 _ (mem_range.mpr (by omega))
  by_cases h14 : i < 89
  · rw [show 600+i=688+(i-88) by omega]
    exact row7_688 _ (mem_range.mpr (by omega))
  by_cases h15 : i < 90
  · rw [show 600+i=689+(i-89) by omega]
    exact row7_689 _ (mem_range.mpr (by omega))
  by_cases h16 : i < 95
  · rw [show 600+i=690+(i-90) by omega]
    exact row7_690 _ (mem_range.mpr (by omega))
  by_cases h17 : i < 96
  · rw [show 600+i=695+(i-95) by omega]
    exact row7_695 _ (mem_range.mpr (by omega))
  by_cases h18 : i < 97
  · rw [show 600+i=696+(i-96) by omega]
    exact row7_696 _ (mem_range.mpr (by omega))
  by_cases h19 : i < 98
  · rw [show 600+i=697+(i-97) by omega]
    exact row7_697 _ (mem_range.mpr (by omega))
  by_cases h20 : i < 99
  · rw [show 600+i=698+(i-98) by omega]
    exact row7_698 _ (mem_range.mpr (by omega))
  by_cases h21 : i < 100
  · rw [show 600+i=699+(i-99) by omega]
    exact row7_699 _ (mem_range.mpr (by omega))
  omega

#print axioms row7
end RecordPacking.Matrix