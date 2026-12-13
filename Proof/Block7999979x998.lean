import BlocksEight
namespace RecordPacking.Window
open Strips
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

theorem head7999979_998 : total (firstBill 7999979 w998) 1 15 = 14180493581521767 := by decide +kernel
theorem mid7999979_998 : total (groupBill 7999979 10 100 10000 block10_998) 2000 13 = 280297903137489 := by decide +kernel
theorem fin7999979_998 : total (groupBill 7999979 100 10 10000 block100_998) 1000 14 = 615222044522739 := by decide +kernel

#print axioms head7999979_998
#print axioms mid7999979_998
#print axioms fin7999979_998
end RecordPacking.Window
