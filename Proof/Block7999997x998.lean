import BlocksEight
namespace RecordPacking.Window
open Strips
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

theorem head7999997_998 : total (firstBill 7999997 w998) 1 15 = 14140081658135187 := by decide +kernel
theorem mid7999997_998 : total (groupBill 7999997 10 100 10000 block10_998) 2000 13 = 280589202124884 := by decide +kernel
theorem fin7999997_998 : total (groupBill 7999997 100 10 10000 block100_998) 1000 14 = 613407393201681 := by decide +kernel

#print axioms head7999997_998
#print axioms mid7999997_998
#print axioms fin7999997_998
end RecordPacking.Window
