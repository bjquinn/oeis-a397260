import LastParts
namespace RecordPacking.Quarter.Last
open Strips
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
theorem row50 : checkRow 159 50 packed159 = true := by decide +kernel
theorem row51 : checkRow 159 51 packed159 = true := by decide +kernel
theorem row52 : checkRow 159 52 packed159 = true := by decide +kernel
theorem row53 : checkRow 159 53 packed159 = true := by decide +kernel
theorem row54 : checkRow 159 54 packed159 = true := by decide +kernel
theorem row55 : checkRow 159 55 packed159 = true := by decide +kernel
theorem row56 : checkRow 159 56 packed159 = true := by decide +kernel
theorem row57 : checkRow 159 57 packed159 = true := by decide +kernel
theorem row58 : checkRow 159 58 packed159 = true := by decide +kernel
theorem row59 : checkRow 159 59 packed159 = true := by decide +kernel
theorem dec5 : decade 5 := by
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
#print axioms dec5

end RecordPacking.Quarter.Last
