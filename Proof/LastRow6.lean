import LastParts
namespace RecordPacking.Quarter.Last
open Strips
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
theorem dec6 : decade 6 := by unfold decade; decide +kernel
#print axioms dec6

end RecordPacking.Quarter.Last
