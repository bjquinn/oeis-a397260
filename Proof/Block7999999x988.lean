import NextStrips
namespace RecordPacking.Window
open Strips
set_option maxRecDepth 18000
set_option maxHeartbeats 20000000

private theorem joinB7999999x988 (f : ℕ → ℕ) (a j : ℕ) {u v : ℕ} (x : total f a j = u) (y : total f (a+2^j) j = v) :
    total f a (j+1) = u+v := by rw [total,x,y]

theorem head7999999_988 : total (firstBill 7999999 w988) 1 15 = 14558453672735592 := by decide +kernel
#print axioms head7999999_988
theorem mid7999999_988 : total (groupBill 7999999 5 200 20000 block5_988) 4000 14 = 298722864714309 := by decide +kernel
#print axioms mid7999999_988
theorem fin7999999_988p0 : total (groupBill 7999999 20 50 50000 block20_988) 5000 13 = 302482414983690 := by decide +kernel
theorem fin7999999_988p1 : total (groupBill 7999999 20 50 50000 block20_988) 13192 13 = 84680972500158 := by decide +kernel
theorem fin7999999_988p2 : total (groupBill 7999999 20 50 50000 block20_988) 21384 13 = 44227300094118 := by decide +kernel
theorem fin7999999_988p3 : total (groupBill 7999999 20 50 50000 block20_988) 29576 13 = 8159561176275 := by decide +kernel
theorem fin7999999_988p4 : total (groupBill 7999999 20 50 50000 block20_988) 37768 13 = 42426022234014 := by decide +kernel
theorem fin7999999_988p5 : total (groupBill 7999999 20 50 50000 block20_988) 45960 13 = 14010542781840 := by decide +kernel
theorem fin7999999_988p6 : total (groupBill 7999999 20 50 50000 block20_988) 54152 13 = 0 := by decide +kernel
theorem fin7999999_988p7 : total (groupBill 7999999 20 50 50000 block20_988) 62344 13 = 0 := by decide +kernel
theorem fin7999999_988 : total (groupBill 7999999 20 50 50000 block20_988) 5000 16 = 495986813770095 :=
  (joinB7999999x988 (groupBill 7999999 20 50 50000 block20_988) 5000 15 (joinB7999999x988 (groupBill 7999999 20 50 50000 block20_988) 5000 14 (joinB7999999x988 (groupBill 7999999 20 50 50000 block20_988) 5000 13 fin7999999_988p0 fin7999999_988p1) (joinB7999999x988 (groupBill 7999999 20 50 50000 block20_988) 21384 13 fin7999999_988p2 fin7999999_988p3)) (joinB7999999x988 (groupBill 7999999 20 50 50000 block20_988) 37768 14 (joinB7999999x988 (groupBill 7999999 20 50 50000 block20_988) 37768 13 fin7999999_988p4 fin7999999_988p5) (joinB7999999x988 (groupBill 7999999 20 50 50000 block20_988) 54152 13 fin7999999_988p6 fin7999999_988p7)))
#print axioms fin7999999_988
end RecordPacking.Window
