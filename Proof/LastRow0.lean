import LastParts
namespace RecordPacking.Quarter.Last
open Strips
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
theorem dec0 : decade 0 := by unfold decade; decide +kernel
#print axioms dec0

end RecordPacking.Quarter.Last
