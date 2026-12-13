import ExpSpecial
import Bills9999997
namespace RecordPacking.Simd
open Window Short Short.Fixed.Frontier Short.Fixed.Frontier.Link OMA.S_oeis_a397260 Finset Strips
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

theorem rest9999997_998 : total (exceptionCost 9999997 w998) 1 10 = 42895269103824 := by decide +kernel

theorem paid9999997_998 : Payment 9999997 998 10 := by
  refine plus_paid (g:=w998) (by decide) (safe_of ⟨by decide,by decide,tab998⟩)
    (triple_plain (P:=9999997) (r:=998) (g:=w998) (safe_of ⟨by decide,by decide,tab998⟩) (by decide) ?_)
    rest9999997_998 charge9999997_998 (by decide +kernel)
  intro p hp
  have up := (mem_Ico.mp hp).2
  have ne : p ≠ lastP := by unfold lastP; omega
  rw [goal, if_neg (by simp [ne])]
#print axioms paid9999997_998
end RecordPacking.Simd
