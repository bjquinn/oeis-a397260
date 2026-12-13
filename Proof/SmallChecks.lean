import GridMany
namespace RecordPacking.Grid
open Finset

set_option maxRecDepth 14000
set_option maxHeartbeats 13000000
theorem early_checks : ∀ p ∈ Ico 20 38, check vec p 3200000 = true := by decide +kernel

theorem span : ∀ i ∈ range 59, (mask 4).testBit i = true := by decide +kernel

#print axioms early_checks
#print axioms span
end RecordPacking.Grid
