import LastParts
namespace RecordPacking.Quarter.Last
open Strips
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
theorem row80 : checkRow 159 80 packed159 = true := by decide +kernel
theorem row81 : checkRow 159 81 packed159 = true := by decide +kernel
theorem row82 : checkRow 159 82 packed159 = true := by decide +kernel
theorem row83 : checkRow 159 83 packed159 = true := by decide +kernel
theorem row84 : checkRow 159 84 packed159 = true := by decide +kernel
theorem row85 : checkRow 159 85 packed159 = true := by decide +kernel
theorem row86 : checkRow 159 86 packed159 = true := by decide +kernel
theorem row87 : checkRow 159 87 packed159 = true := by decide +kernel
theorem row88 : checkRow 159 88 packed159 = true := by decide +kernel
theorem row89 : checkRow 159 89 packed159 = true := by decide +kernel
theorem dec8 : decade 8 := by
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row80
  · exact row81
  · exact row82
  · exact row83
  · exact row84
  · exact row85
  · exact row86
  · exact row87
  · exact row88
  · exact row89
#print axioms dec8

end RecordPacking.Quarter.Last
