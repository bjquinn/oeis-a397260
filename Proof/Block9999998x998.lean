import NextStrips
namespace RecordPacking.Window
open Strips
set_option maxRecDepth 18000
set_option maxHeartbeats 20000000

private theorem joinB9999998x998 (f : ℕ → ℕ) (a j : ℕ) {u v : ℕ} (x : total f a j = u) (y : total f (a+2^j) j = v) :
    total f a (j+1) = u+v := by rw [total,x,y]

theorem head9999998_998 : total (firstBill 9999998 w998) 1 15 = 16593999490196676 := by decide +kernel
#print axioms head9999998_998
theorem mid9999998_998p0 : total (groupBill 9999998 2 500 50000 block2_998) 10000 13 = 105683390424315 := by decide +kernel
theorem mid9999998_998p1 : total (groupBill 9999998 2 500 50000 block2_998) 18192 13 = 32674203133146 := by decide +kernel
theorem mid9999998_998p2 : total (groupBill 9999998 2 500 50000 block2_998) 26384 13 = 26370534515157 := by decide +kernel
theorem mid9999998_998p3 : total (groupBill 9999998 2 500 50000 block2_998) 34576 13 = 8214836261058 := by decide +kernel
theorem mid9999998_998p4 : total (groupBill 9999998 2 500 50000 block2_998) 42768 13 = 675603997209 := by decide +kernel
theorem mid9999998_998p5 : total (groupBill 9999998 2 500 50000 block2_998) 50960 13 = 0 := by decide +kernel
theorem mid9999998_998p6 : total (groupBill 9999998 2 500 50000 block2_998) 59152 13 = 0 := by decide +kernel
theorem mid9999998_998p7 : total (groupBill 9999998 2 500 50000 block2_998) 67344 13 = 0 := by decide +kernel
theorem mid9999998_998 : total (groupBill 9999998 2 500 50000 block2_998) 10000 16 = 173618568330885 :=
  (joinB9999998x998 (groupBill 9999998 2 500 50000 block2_998) 10000 15 (joinB9999998x998 (groupBill 9999998 2 500 50000 block2_998) 10000 14 (joinB9999998x998 (groupBill 9999998 2 500 50000 block2_998) 10000 13 mid9999998_998p0 mid9999998_998p1) (joinB9999998x998 (groupBill 9999998 2 500 50000 block2_998) 26384 13 mid9999998_998p2 mid9999998_998p3)) (joinB9999998x998 (groupBill 9999998 2 500 50000 block2_998) 42768 14 (joinB9999998x998 (groupBill 9999998 2 500 50000 block2_998) 42768 13 mid9999998_998p4 mid9999998_998p5) (joinB9999998x998 (groupBill 9999998 2 500 50000 block2_998) 59152 13 mid9999998_998p6 mid9999998_998p7)))
#print axioms mid9999998_998
theorem fin9999998_998p0 : total (groupBill 9999998 10 100 100000 block10_998) 10000 13 = 187121742788403 := by decide +kernel
theorem fin9999998_998p1 : total (groupBill 9999998 10 100 100000 block10_998) 18192 13 = 69268047652611 := by decide +kernel
theorem fin9999998_998p2 : total (groupBill 9999998 10 100 100000 block10_998) 26384 13 = 39329331193944 := by decide +kernel
theorem fin9999998_998p3 : total (groupBill 9999998 10 100 100000 block10_998) 34576 13 = 34817417600256 := by decide +kernel
theorem fin9999998_998p4 : total (groupBill 9999998 10 100 100000 block10_998) 42768 13 = 9495913964481 := by decide +kernel
theorem fin9999998_998p5 : total (groupBill 9999998 10 100 100000 block10_998) 50960 13 = 17352790902135 := by decide +kernel
theorem fin9999998_998p6 : total (groupBill 9999998 10 100 100000 block10_998) 59152 13 = 12115555465302 := by decide +kernel
theorem fin9999998_998p7 : total (groupBill 9999998 10 100 100000 block10_998) 67344 13 = 7187832957285 := by decide +kernel
theorem fin9999998_998p8 : total (groupBill 9999998 10 100 100000 block10_998) 75536 13 = 3381321991266 := by decide +kernel
theorem fin9999998_998p9 : total (groupBill 9999998 10 100 100000 block10_998) 83728 13 = 1426023522216 := by decide +kernel
theorem fin9999998_998p10 : total (groupBill 9999998 10 100 100000 block10_998) 91920 13 = 0 := by decide +kernel
theorem fin9999998_998p11 : total (groupBill 9999998 10 100 100000 block10_998) 100112 13 = 0 := by decide +kernel
theorem fin9999998_998p12 : total (groupBill 9999998 10 100 100000 block10_998) 108304 13 = 0 := by decide +kernel
theorem fin9999998_998p13 : total (groupBill 9999998 10 100 100000 block10_998) 116496 13 = 0 := by decide +kernel
theorem fin9999998_998p14 : total (groupBill 9999998 10 100 100000 block10_998) 124688 13 = 0 := by decide +kernel
theorem fin9999998_998p15 : total (groupBill 9999998 10 100 100000 block10_998) 132880 13 = 0 := by decide +kernel
theorem fin9999998_998 : total (groupBill 9999998 10 100 100000 block10_998) 10000 17 = 381495978037899 :=
  (joinB9999998x998 (groupBill 9999998 10 100 100000 block10_998) 10000 16 (joinB9999998x998 (groupBill 9999998 10 100 100000 block10_998) 10000 15 (joinB9999998x998 (groupBill 9999998 10 100 100000 block10_998) 10000 14 (joinB9999998x998 (groupBill 9999998 10 100 100000 block10_998) 10000 13 fin9999998_998p0 fin9999998_998p1) (joinB9999998x998 (groupBill 9999998 10 100 100000 block10_998) 26384 13 fin9999998_998p2 fin9999998_998p3)) (joinB9999998x998 (groupBill 9999998 10 100 100000 block10_998) 42768 14 (joinB9999998x998 (groupBill 9999998 10 100 100000 block10_998) 42768 13 fin9999998_998p4 fin9999998_998p5) (joinB9999998x998 (groupBill 9999998 10 100 100000 block10_998) 59152 13 fin9999998_998p6 fin9999998_998p7))) (joinB9999998x998 (groupBill 9999998 10 100 100000 block10_998) 75536 15 (joinB9999998x998 (groupBill 9999998 10 100 100000 block10_998) 75536 14 (joinB9999998x998 (groupBill 9999998 10 100 100000 block10_998) 75536 13 fin9999998_998p8 fin9999998_998p9) (joinB9999998x998 (groupBill 9999998 10 100 100000 block10_998) 91920 13 fin9999998_998p10 fin9999998_998p11)) (joinB9999998x998 (groupBill 9999998 10 100 100000 block10_998) 108304 14 (joinB9999998x998 (groupBill 9999998 10 100 100000 block10_998) 108304 13 fin9999998_998p12 fin9999998_998p13) (joinB9999998x998 (groupBill 9999998 10 100 100000 block10_998) 124688 13 fin9999998_998p14 fin9999998_998p15))))
#print axioms fin9999998_998
end RecordPacking.Window
