import WindowGrid
namespace RecordPacking.Window
open Strips
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

theorem run0 : total term 1 13 = 14020588604000151 := by decide +kernel
theorem run1 : total term 8193 13 = 22104663630705 := by decide +kernel
theorem run2 : total term 16385 13 = 10622946126429 := by decide +kernel
theorem run3 : total term 24577 13 = 6021917914068 := by decide +kernel
theorem run4 : total term 32769 13 = 2391993246339 := by decide +kernel
theorem run5 : total term 40961 13 = 3509074589931 := by decide +kernel
theorem run6 : total term 49153 13 = 2037190533102 := by decide +kernel
theorem run7 : total term 57345 13 = 1193185670598 := by decide +kernel
theorem run8 : total term 65537 13 = 336930634305 := by decide +kernel
theorem run9 : total term 73729 13 = 2304873568845 := by decide +kernel
theorem run10 : total term 81921 13 = 3266370375975 := by decide +kernel
theorem run11 : total term 90113 13 = 3156028723008 := by decide +kernel
theorem run12 : total term 98305 13 = 14729887080 := by decide +kernel

#print axioms run12
end RecordPacking.Window
