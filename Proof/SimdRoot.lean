import SimdPart
namespace RecordPacking.Simd
open Window Short Short.Fixed.Frontier Short.Fixed.Frontier.Link OMA.S_oeis_a397260 Finset Strips

theorem paid {P r c b j v u : ℕ} {g : ℕ → ℕ}
    (target : ∀ p ∈ window P, goal p r c = standard c)
    (hs : Safe r g) (hb : b*1000=B c*10^(j+3)) (hj : j≤4)
    (h1 : total (early P g) 1 10=u) (h2 : Paid P g 1 b v)
    (ok : 100*(u+9*v+(1017-standard c)*9^14)+cap100 c*5^(j+3)*9^(13-j) < 100*(1017*9^14)) :
    Payment P r c := by
  have a := (early_le (P:=P) (c:=c) hs).trans_eq h1
  have d := h2.2 (rate P r c) (safe_rate hs)
  have hn : 1000 ≤ b*1000 := Nat.le_mul_of_pos_left _ h2.1
  have s := Nat.add_le_add a d
  rw [show 1*1000=1000 by decide, sum_Ico_consecutive _ (by decide : 1≤1000) hn] at s
  have x := join_any target hb.symm (by omega) s
  refine Or.inl ⟨j,hj,?_⟩
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 100 x) _).trans_lt ok

theorem cap998 : ∀ i < 1000, w998 i ≤ 1024 := by
  intro i _
  unfold w998 extract
  omega

#print axioms paid
#print axioms cap998
end RecordPacking.Simd
