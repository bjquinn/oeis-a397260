import LastParts
namespace RecordPacking.Quarter.Last
open Strips
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
theorem row70 : checkRow 159 70 packed159 = true := by decide +kernel
theorem row71 : checkRow 159 71 packed159 = true := by decide +kernel
theorem row72 : checkRow 159 72 packed159 = true := by decide +kernel
theorem row73 : checkRow 159 73 packed159 = true := by decide +kernel
theorem row74 : checkRow 159 74 packed159 = true := by decide +kernel
theorem row75 : checkRow 159 75 packed159 = true := by decide +kernel
theorem row76 : checkRow 159 76 packed159 = true := by decide +kernel
theorem row77 : checkRow 159 77 packed159 = true := by decide +kernel
theorem row78 : checkRow 159 78 packed159 = true := by decide +kernel
theorem row79 : checkRow 159 79 packed159 = true := by decide +kernel
theorem dec7 : decade 7 := by
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row70
  · exact row71
  · exact row72
  · exact row73
  · exact row74
  · exact row75
  · exact row76
  · exact row77
  · exact row78
  · exact row79
#print axioms dec7

end RecordPacking.Quarter.Last
