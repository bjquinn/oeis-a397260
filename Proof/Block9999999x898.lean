import NextStrips
namespace RecordPacking.Window
open Strips
set_option maxRecDepth 18000
set_option maxHeartbeats 20000000

private theorem joinB9999999x898 (f : ℕ → ℕ) (a j : ℕ) {u v : ℕ} (x : total f a j = u) (y : total f (a+2^j) j = v) :
    total f a (j+1) = u+v := by rw [total,x,y]

theorem head9999999_898 : total (firstBill 9999999 w898) 1 15 = 16625630448126567 := by decide +kernel
#print axioms head9999999_898
theorem mid9999999_898p0 : total (groupBill 9999999 2 500 50000 block2_898) 10000 13 = 107384512379616 := by decide +kernel
theorem mid9999999_898p1 : total (groupBill 9999999 2 500 50000 block2_898) 18192 13 = 34259202858672 := by decide +kernel
theorem mid9999999_898p2 : total (groupBill 9999999 2 500 50000 block2_898) 26384 13 = 25872384286890 := by decide +kernel
theorem mid9999999_898p3 : total (groupBill 9999999 2 500 50000 block2_898) 34576 13 = 8165577184146 := by decide +kernel
theorem mid9999999_898p4 : total (groupBill 9999999 2 500 50000 block2_898) 42768 13 = 682097566329 := by decide +kernel
theorem mid9999999_898p5 : total (groupBill 9999999 2 500 50000 block2_898) 50960 13 = 0 := by decide +kernel
theorem mid9999999_898p6 : total (groupBill 9999999 2 500 50000 block2_898) 59152 13 = 0 := by decide +kernel
theorem mid9999999_898p7 : total (groupBill 9999999 2 500 50000 block2_898) 67344 13 = 0 := by decide +kernel
theorem mid9999999_898 : total (groupBill 9999999 2 500 50000 block2_898) 10000 16 = 176363774275653 :=
  (joinB9999999x898 (groupBill 9999999 2 500 50000 block2_898) 10000 15 (joinB9999999x898 (groupBill 9999999 2 500 50000 block2_898) 10000 14 (joinB9999999x898 (groupBill 9999999 2 500 50000 block2_898) 10000 13 mid9999999_898p0 mid9999999_898p1) (joinB9999999x898 (groupBill 9999999 2 500 50000 block2_898) 26384 13 mid9999999_898p2 mid9999999_898p3)) (joinB9999999x898 (groupBill 9999999 2 500 50000 block2_898) 42768 14 (joinB9999999x898 (groupBill 9999999 2 500 50000 block2_898) 42768 13 mid9999999_898p4 mid9999999_898p5) (joinB9999999x898 (groupBill 9999999 2 500 50000 block2_898) 59152 13 mid9999999_898p6 mid9999999_898p7)))
#print axioms mid9999999_898
theorem fin9999999_898p0 : total (groupBill 9999999 10 100 100000 block10_898) 10000 13 = 187892483862114 := by decide +kernel
theorem fin9999999_898p1 : total (groupBill 9999999 10 100 100000 block10_898) 18192 13 = 69794150316183 := by decide +kernel
theorem fin9999999_898p2 : total (groupBill 9999999 10 100 100000 block10_898) 26384 13 = 39142052824941 := by decide +kernel
theorem fin9999999_898p3 : total (groupBill 9999999 10 100 100000 block10_898) 34576 13 = 34863295722084 := by decide +kernel
theorem fin9999999_898p4 : total (groupBill 9999999 10 100 100000 block10_898) 42768 13 = 9651540999735 := by decide +kernel
theorem fin9999999_898p5 : total (groupBill 9999999 10 100 100000 block10_898) 50960 13 = 17400799840248 := by decide +kernel
theorem fin9999999_898p6 : total (groupBill 9999999 10 100 100000 block10_898) 59152 13 = 11978643352914 := by decide +kernel
theorem fin9999999_898p7 : total (groupBill 9999999 10 100 100000 block10_898) 67344 13 = 7207206770853 := by decide +kernel
theorem fin9999999_898p8 : total (groupBill 9999999 10 100 100000 block10_898) 75536 13 = 3423286025406 := by decide +kernel
theorem fin9999999_898p9 : total (groupBill 9999999 10 100 100000 block10_898) 83728 13 = 1415618446941 := by decide +kernel
theorem fin9999999_898p10 : total (groupBill 9999999 10 100 100000 block10_898) 91920 13 = 0 := by decide +kernel
theorem fin9999999_898p11 : total (groupBill 9999999 10 100 100000 block10_898) 100112 13 = 0 := by decide +kernel
theorem fin9999999_898p12 : total (groupBill 9999999 10 100 100000 block10_898) 108304 13 = 0 := by decide +kernel
theorem fin9999999_898p13 : total (groupBill 9999999 10 100 100000 block10_898) 116496 13 = 0 := by decide +kernel
theorem fin9999999_898p14 : total (groupBill 9999999 10 100 100000 block10_898) 124688 13 = 0 := by decide +kernel
theorem fin9999999_898p15 : total (groupBill 9999999 10 100 100000 block10_898) 132880 13 = 0 := by decide +kernel
theorem fin9999999_898 : total (groupBill 9999999 10 100 100000 block10_898) 10000 17 = 382769078161419 :=
  (joinB9999999x898 (groupBill 9999999 10 100 100000 block10_898) 10000 16 (joinB9999999x898 (groupBill 9999999 10 100 100000 block10_898) 10000 15 (joinB9999999x898 (groupBill 9999999 10 100 100000 block10_898) 10000 14 (joinB9999999x898 (groupBill 9999999 10 100 100000 block10_898) 10000 13 fin9999999_898p0 fin9999999_898p1) (joinB9999999x898 (groupBill 9999999 10 100 100000 block10_898) 26384 13 fin9999999_898p2 fin9999999_898p3)) (joinB9999999x898 (groupBill 9999999 10 100 100000 block10_898) 42768 14 (joinB9999999x898 (groupBill 9999999 10 100 100000 block10_898) 42768 13 fin9999999_898p4 fin9999999_898p5) (joinB9999999x898 (groupBill 9999999 10 100 100000 block10_898) 59152 13 fin9999999_898p6 fin9999999_898p7))) (joinB9999999x898 (groupBill 9999999 10 100 100000 block10_898) 75536 15 (joinB9999999x898 (groupBill 9999999 10 100 100000 block10_898) 75536 14 (joinB9999999x898 (groupBill 9999999 10 100 100000 block10_898) 75536 13 fin9999999_898p8 fin9999999_898p9) (joinB9999999x898 (groupBill 9999999 10 100 100000 block10_898) 91920 13 fin9999999_898p10 fin9999999_898p11)) (joinB9999999x898 (groupBill 9999999 10 100 100000 block10_898) 108304 14 (joinB9999999x898 (groupBill 9999999 10 100 100000 block10_898) 108304 13 fin9999999_898p12 fin9999999_898p13) (joinB9999999x898 (groupBill 9999999 10 100 100000 block10_898) 124688 13 fin9999999_898p14 fin9999999_898p15))))
#print axioms fin9999999_898
end RecordPacking.Window
