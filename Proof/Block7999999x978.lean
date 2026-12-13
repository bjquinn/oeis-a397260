import BlocksEight
namespace RecordPacking.Window
open Strips
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

theorem head7999999_978 : total (firstBill 7999999 w978) 1 15 = 14066357122515141 := by decide +kernel
theorem mid7999999_978 : total (groupBill 7999999 10 100 10000 block10_978) 2000 13 = 280978698960702 := by decide +kernel
theorem fin7999999_978 : total (groupBill 7999999 100 10 10000 block100_978) 1000 14 = 614823459407397 := by decide +kernel

#print axioms head7999999_978
#print axioms mid7999999_978
#print axioms fin7999999_978
end RecordPacking.Window
