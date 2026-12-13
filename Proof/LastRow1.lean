import LastParts
namespace RecordPacking.Quarter.Last
open Strips
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
theorem dec1 : decade 1 := by unfold decade; decide +kernel
#print axioms dec1

end RecordPacking.Quarter.Last
