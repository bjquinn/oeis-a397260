import QuickCaps
namespace RecordPacking.Simd
open Window Short Short.Fixed.Frontier Short.Fixed.Frontier.Link OMA.S_oeis_a397260 Finset Strips
set_option maxHeartbeats 2200000

def basic (P r q : ℕ) :=
  (window P).sup (fun p => Short.Fixed.other p r (skip p r 10) q)

def tripleFee (P r : ℕ) :=
  lump P r 10 (fun p => Short.Fixed.triple p r (skip p r 10))

def exceptionCost (P : ℕ) (g : ℕ → ℕ) (q : ℕ) :=
  if 3≤q ∧ q<1000 ∧ q≠14 then fullTerm P g q else 0

theorem basic_le (P r q : ℕ) : basic P r q ≤ rate P r 10 q := by
  unfold basic rate
  apply Finset.sup_le
  intro p hp
  apply le_trans _ (le_sup (f:=fun t => Short.Fixed.allowance t r 10 (skip t r 10) q) hp)
  rw [Short.Fixed.other]
  split
  · exact Nat.zero_le _
  · exact le_rfl

theorem one_rate {P r : ℕ} {g : ℕ → ℕ} (hs : Safe r g) (q : ℕ) :
    rate P r 10 q ≤ fullTerm P g q := by
  have h : rate P r 10 q ≤ 9*peak 7 (P*1000000/q) (((P+1)*1000000-1)/q)*g (q%1000) :=
    spend_weight hs (fun p hp => peak_ok 7 (Nat.div_le_div_right (mem_Ico.mp hp).1)
      (Nat.div_le_div_right (Nat.le_sub_one_of_lt (mem_Ico.mp hp).2)))
  apply h.trans
  dsimp only [fullTerm]
  split
  next e => rw [e,mul_zero]
  next => exact le_rfl

theorem erase_bound {P r : ℕ} {g : ℕ → ℕ} (hs : Safe r g) :
    (∑ q ∈ (Ico 3 1000).erase 14, basic P r q) ≤ total (exceptionCost P g) 1 10 := by
  rw [total_eq]
  have b (q : ℕ) (hq : q ∈ (Ico 3 1000).erase 14) :
      basic P r q ≤ exceptionCost P g q := by
    obtain ⟨ne,hh⟩ := mem_erase.mp hq
    obtain ⟨l,u⟩ := mem_Ico.mp hh
    rw [exceptionCost,if_pos ⟨l,u,ne⟩]
    exact (basic_le P r q).trans (one_rate hs q)
  apply le_trans (sum_le_sum b)
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    have a := mem_Ico.mp (mem_erase.mp hq).2
    rw [mem_Ico]
    omega
  · intro _ _ _
    exact Nat.zero_le _

theorem triple_plain {P r : ℕ} {g : ℕ → ℕ}
    (hs : Safe r g) (ne : ¬ (P=9799999 ∧ r=998))
    (clear : ∀ p ∈ window P, goal p r 10 = standard 10) :
    tripleFee P r ≤ fullTerm P g 1 + fullTerm P g 2 +
      (1017-846)*9^14 + fullTerm P g 14 := by
  have h (q : ℕ) := one_rate (P:=P) hs q
  have h12 := first_pair clear
  unfold tripleFee lump
  apply Finset.sup_le
  intro p hp
  have pre : p/10^6=P := Nat.div_eq_of_lt_le (mem_Ico.mp hp).1 (mem_Ico.mp hp).2
  have b : Short.Fixed.paired p r 10 (skip p r 10) + (1017-goal p r 10)*9^14 ≤
      rate P r 10 1 + rate P r 10 2 + (1017-846)*9^14 :=
    (le_sup (f:=fun a => Short.Fixed.paired a r 10 (skip a r 10)+(1017-goal a r 10)*9^14) hp).trans h12
  have f : Short.Fixed.allowance p r 10 (skip p r 10) 14 ≤ rate P r 10 14 :=
    le_sup (f:=fun t => Short.Fixed.allowance t r 10 (skip t r 10) 14) hp
  dsimp only
  rw [Short.Fixed.triple,pre,if_neg ne,add_right_comm]
  exact Nat.add_le_add (b.trans (Nat.add_le_add_right (Nat.add_le_add (h 1) (h 2)) _)) (f.trans (h 14))

theorem plus_paid {P r t x v : ℕ} {g : ℕ → ℕ}
    (hr : r%100=78 ∨ r%100=98 ∨ r%100=88)
    (hs : Safe r g) (ht : tripleFee P r ≤ t)
    (h1 : total (exceptionCost P g) 1 10=x) (h2 : Paid P g 1 10000 v)
    (ok : 1000 * (t+(x+9*v)) + Paired.price1000 r * 9^16 < 1000 * (1017*9^14)) :
    Payment P r 10 := by
  have a := (erase_bound (P:=P) hs).trans_eq h1
  have b := h2.2 (rate P r 10) (safe_rate hs)
  have z : (∑ q ∈ Ico 1000 (10^7), basic P r q) ≤ 9*v :=
    (sum_le_sum fun q _ => basic_le P r q).trans b
  have ss : (Ico 3 (10^7) : Finset ℕ).erase 14 =
      (Ico 3 1000).erase 14 ∪ Ico 1000 (10^7) := by
    ext i
    simp only [mem_erase,mem_union,mem_Ico]
    omega
  have dd : Disjoint ((Ico 3 1000 : Finset ℕ).erase 14) (Ico 1000 (10^7)) := by
    rw [disjoint_left]
    intro i h1' h2'
    exact (Nat.not_lt_of_ge (mem_Ico.mp h2').1) (mem_Ico.mp (mem_erase.mp h1').2).2
  have all : Plus P r ≤ t+(x+9*v) := by
    change tripleFee P r + (∑ q ∈ (Ico 3 (10^7)).erase 14, basic P r q) ≤ _
    rw [ss,sum_union dd]
    exact Nat.add_le_add ht (Nat.add_le_add a z)
  exact Or.inr ⟨rfl,hr,(Nat.add_le_add_right (Nat.mul_le_mul_left 1000 all) _).trans_lt ok⟩

#print axioms triple_plain
#print axioms plus_paid
end RecordPacking.Simd
