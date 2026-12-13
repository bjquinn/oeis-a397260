import ExpCost
namespace RecordPacking.Simd
open Window Short Short.Fixed.Frontier Short.Fixed.Frontier.Link OMA.S_oeis_a397260 Finset Strips
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000


theorem triple97 : tripleFee 9799999 998 ≤ 88*9^15 + (1017-846)*9^14 := by
  unfold tripleFee lump
  apply Finset.sup_le
  intro p hp
  have pre : p/10^6=9799999 := Nat.div_eq_of_lt_le (mem_Ico.mp hp).1 (mem_Ico.mp hp).2
  have ne : p≠lastP := by unfold lastP; omega
  dsimp only
  rw [Short.Fixed.triple,if_pos ⟨pre,rfl⟩,goal,if_neg (by simp [ne])]
  exact le_rfl

theorem triple99 : tripleFee 9999999 998 ≤ 972*9^14 + fullTerm 9999999 w998 14 := by
  have hs : Safe 998 w998 := safe_of ⟨by decide,by decide,tab998⟩
  unfold tripleFee lump
  apply Finset.sup_le
  intro p hp
  have pre : p/10^6=9999999 := Nat.div_eq_of_lt_le (mem_Ico.mp hp).1 (mem_Ico.mp hp).2
  have h (q : ℕ) : Short.Fixed.allowance p 998 10 (skip p 998 10) q ≤ fullTerm 9999999 w998 q :=
    le_trans (le_sup (f:=fun t => Short.Fixed.allowance t 998 10 (skip t 998 10) q) hp)
      (one_rate (P:=9999999) hs q)
  dsimp only
  rw [Short.Fixed.triple,pre,if_neg (by decide),add_right_comm]
  apply Nat.add_le_add _ (h 14)
  by_cases e : p=lastP
  · rw [goal,if_pos ⟨rfl,e,rfl⟩,Nat.sub_self,zero_mul,add_zero]
    have a := (Nat.add_le_add (h 1) (h 2)).trans (by decide +kernel :
      fullTerm 9999999 w998 1 + fullTerm 9999999 w998 2 ≤ 972*9^14)
    unfold Short.Fixed.paired
    dsimp only
    split
    · exact (min_le_left _ _).trans a
    · exact a
  · have l : 9*10^12 ≤ p := by omega
    have s : skip p 998 10 = 4 := by rw [skip,if_neg (by simp [e])]; rfl
    rw [goal,if_neg (by simp [e]),s]
    unfold Short.Fixed.paired
    dsimp only
    rw [if_pos ⟨rfl,l,by decide,by decide⟩]
    exact (Nat.add_le_add_right (min_le_right _ _) _).trans (by decide)

#print axioms triple97
#print axioms triple99
end RecordPacking.Simd
