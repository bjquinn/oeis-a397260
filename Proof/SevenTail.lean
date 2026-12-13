import SevenGrid
import NextTail

namespace RecordPacking.Quarter.Seven
open Finset OMA.S_oeis_a397260 Strips
set_option maxRecDepth 14000
set_option maxHeartbeats 14000000

theorem small1 : total (Next.extra 30000 3500) 1 15 = 1168030 := by decide +kernel
theorem small2 : total (Next.extra 40000 5200) 1 16 = 1990362 := by decide +kernel
theorem small3 : total (Next.extra 50000 7500) 1 16 = 2577167 := by decide +kernel
theorem small4 : total (Next.extra 80000 14500) 1 17 = 4977028 := by decide +kernel
theorem small5 : total (Next.extra 10000 1400) 1 14 = 761914 := by decide +kernel

theorem small_divisors {m p : ℕ} (hm : 0<m) (hu : m<160000000) (ep : m/1000000=p) :
    (∑ d ∈ m.divisors.filter (fun d => d*2000 ≤ m), digProd d) ≤ reserveAt p := by
  unfold reserveAt
  split
  · have b := Next.mass_cap (d:=30000) (t:=3500) (k:=15) (Q:=2000) hm (by omega) (by decide) (by decide)
    have cnt := Next.cap (M:=60000000) (N:=760) hm (by omega) (by decide +kernel)
    rw [small1] at b
    omega
  split
  · have b := Next.mass_cap (d:=40000) (t:=5200) (k:=16) (Q:=2000) hm (by omega) (by decide) (by decide)
    have cnt := Next.cap (M:=80000000) (N:=810) hm (by omega) (by decide +kernel)
    rw [small2] at b
    omega
  split
  · have b := Next.mass_cap (d:=50000) (t:=7500) (k:=16) (Q:=2000) hm (by omega) (by decide) (by decide)
    have cnt := Next.cap (M:=100000000) (N:=855) hm (by omega) (by decide +kernel)
    rw [small3] at b
    omega
  · have b := Next.mass_cap (d:=80000) (t:=14500) (k:=17) (Q:=2000) hm (by omega) (by decide) (by decide)
    have cnt := Next.cap (M:=160000000) (N:=960) hm (by omega) (by decide +kernel)
    rw [small4] at b
    omega

#print axioms small_divisors
end RecordPacking.Quarter.Seven
