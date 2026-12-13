import BlocksEight
namespace RecordPacking.Window
open Strips
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

theorem head7999799_998 : total (firstBill 7999799 w998) 1 15 = 14277092568456564 := by decide +kernel
theorem mid7999799_998 : total (groupBill 7999799 10 100 10000 block10_998) 2000 13 = 282289906270386 := by decide +kernel
theorem fin7999799_998 : total (groupBill 7999799 100 10 10000 block100_998) 1000 14 = 617338399353939 := by decide +kernel

#print axioms head7999799_998
#print axioms mid7999799_998
#print axioms fin7999799_998
end RecordPacking.Window
