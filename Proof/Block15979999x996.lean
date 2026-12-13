import NextStrips
namespace RecordPacking.Window
open Strips
set_option maxRecDepth 18000
set_option maxHeartbeats 20000000

private theorem joinB15979999x996 (f : ℕ → ℕ) (a j : ℕ) {u v : ℕ} (x : total f a j = u) (y : total f (a+2^j) j = v) :
    total f a (j+1) = u+v := by rw [total,x,y]

theorem head15979999_996 : total (firstBill 15979999 w996) 1 15 = 18351326193059817 := by decide +kernel
#print axioms head15979999_996
theorem mid15979999_996 : total (groupBill 15979999 5 200 20000 block5_996) 4000 14 = 747308886765048 := by decide +kernel
#print axioms mid15979999_996
theorem fin15979999_996p0 : total (groupBill 15979999 50 20 40000 block50_996) 2000 13 = 974210910572862 := by decide +kernel
theorem fin15979999_996p1 : total (groupBill 15979999 50 20 40000 block50_996) 10192 13 = 207408829157883 := by decide +kernel
theorem fin15979999_996p2 : total (groupBill 15979999 50 20 40000 block50_996) 18384 13 = 78104626043625 := by decide +kernel
theorem fin15979999_996p3 : total (groupBill 15979999 50 20 40000 block50_996) 26576 13 = 64155446692209 := by decide +kernel
theorem fin15979999_996p4 : total (groupBill 15979999 50 20 40000 block50_996) 34768 13 = 64843767736020 := by decide +kernel
theorem fin15979999_996p5 : total (groupBill 15979999 50 20 40000 block50_996) 42960 13 = 0 := by decide +kernel
theorem fin15979999_996p6 : total (groupBill 15979999 50 20 40000 block50_996) 51152 13 = 0 := by decide +kernel
theorem fin15979999_996p7 : total (groupBill 15979999 50 20 40000 block50_996) 59344 13 = 0 := by decide +kernel
theorem fin15979999_996 : total (groupBill 15979999 50 20 40000 block50_996) 2000 16 = 1388723580202599 :=
  (joinB15979999x996 (groupBill 15979999 50 20 40000 block50_996) 2000 15 (joinB15979999x996 (groupBill 15979999 50 20 40000 block50_996) 2000 14 (joinB15979999x996 (groupBill 15979999 50 20 40000 block50_996) 2000 13 fin15979999_996p0 fin15979999_996p1) (joinB15979999x996 (groupBill 15979999 50 20 40000 block50_996) 18384 13 fin15979999_996p2 fin15979999_996p3)) (joinB15979999x996 (groupBill 15979999 50 20 40000 block50_996) 34768 14 (joinB15979999x996 (groupBill 15979999 50 20 40000 block50_996) 34768 13 fin15979999_996p4 fin15979999_996p5) (joinB15979999x996 (groupBill 15979999 50 20 40000 block50_996) 51152 13 fin15979999_996p6 fin15979999_996p7)))
#print axioms fin15979999_996
end RecordPacking.Window
