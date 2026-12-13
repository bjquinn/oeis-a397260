import BlocksEight
namespace RecordPacking.Window
open Strips
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

theorem head7997999_998 : total (firstBill 7997999 w998) 1 15 = 14334057111550248 := by decide +kernel
theorem mid7997999_998 : total (groupBill 7997999 10 100 10000 block10_998) 2000 13 = 279102645708993 := by decide +kernel
theorem fin7997999_998 : total (groupBill 7997999 100 10 10000 block100_998) 1000 14 = 610814580415740 := by decide +kernel

#print axioms head7997999_998
#print axioms mid7997999_998
#print axioms fin7997999_998
end RecordPacking.Window
