import GridTable
import GridPack

namespace RecordPacking.Grid
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
theorem pass30 : check vec 30 2477142 = true := by decide +kernel
theorem pass31 : check vec 31 2477142 = true := by decide +kernel
theorem pass32 : check vec 32 2477142 = true := by decide +kernel
theorem pass33 : check vec 33 2477142 = true := by decide +kernel
theorem pass40 : check vec 40 2139068 = true := by decide +kernel

#print axioms pass30
#print axioms pass31
#print axioms pass32
#print axioms pass33
#print axioms pass40
end RecordPacking.Grid
