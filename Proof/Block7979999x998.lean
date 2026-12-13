import MoreStrips
namespace RecordPacking.Window
open Strips
set_option maxRecDepth 18000
set_option maxHeartbeats 20000000

theorem head7979999_998 : total (firstBill 7979999 w998) 1 15 = 14744595201975666 := by decide +kernel
#print axioms head7979999_998
theorem mid7979999_998 : total (groupBill 7979999 10 100 10000 block10_998) 2000 13 = 280634026129992 := by decide +kernel
#print axioms mid7979999_998
private theorem joinB (f : ℕ → ℕ) (a j : ℕ) {u v : ℕ} (x : total f a j = u) (y : total f (a+2^j) j = v) :
    total f a (j+1) = u+v := by rw [total,x,y]

theorem fin7979999_998p0 : total (groupBill 7979999 20 50 50000 block20_998) 5000 13 = 225033728419557 := by decide +kernel
theorem fin7979999_998p1 : total (groupBill 7979999 20 50 50000 block20_998) 13192 13 = 62844360643467 := by decide +kernel
theorem fin7979999_998p2 : total (groupBill 7979999 20 50 50000 block20_998) 21384 13 = 32496035311323 := by decide +kernel
theorem fin7979999_998p3 : total (groupBill 7979999 20 50 50000 block20_998) 29576 13 = 6028236286803 := by decide +kernel
theorem fin7979999_998p4 : total (groupBill 7979999 20 50 50000 block20_998) 37768 13 = 32828055903135 := by decide +kernel
theorem fin7979999_998p5 : total (groupBill 7979999 20 50 50000 block20_998) 45960 13 = 11026152470826 := by decide +kernel
theorem fin7979999_998p6 : total (groupBill 7979999 20 50 50000 block20_998) 54152 13 = 0 := by decide +kernel
theorem fin7979999_998p7 : total (groupBill 7979999 20 50 50000 block20_998) 62344 13 = 0 := by decide +kernel
theorem fin7979999_998 : total (groupBill 7979999 20 50 50000 block20_998) 5000 16 = 370256569035111 :=
  (joinB ((groupBill 7979999 20 50 50000 block20_998)) 5000 15 (joinB ((groupBill 7979999 20 50 50000 block20_998)) 5000 14 (joinB ((groupBill 7979999 20 50 50000 block20_998)) 5000 13 fin7979999_998p0 fin7979999_998p1) (joinB ((groupBill 7979999 20 50 50000 block20_998)) 21384 13 fin7979999_998p2 fin7979999_998p3)) (joinB ((groupBill 7979999 20 50 50000 block20_998)) 37768 14 (joinB ((groupBill 7979999 20 50 50000 block20_998)) 37768 13 fin7979999_998p4 fin7979999_998p5) (joinB ((groupBill 7979999 20 50 50000 block20_998)) 54152 13 fin7979999_998p6 fin7979999_998p7)))
#print axioms fin7979999_998
end RecordPacking.Window
