import LastParts
namespace RecordPacking.Quarter.Last
open Strips
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
theorem dec4 : decade 4 := by unfold decade; decide +kernel
#print axioms dec4

end RecordPacking.Quarter.Last
