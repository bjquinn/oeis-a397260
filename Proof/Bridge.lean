import FrontierHigh
namespace RecordPacking.Short.Fixed.Frontier.Link
open Finset OMA.S_oeis_a397260

def loss (p u v q : ℕ) :=
  if u=1 ∧ q=6 then 9 * digProd (p/q) * 729
  else if v<u ∧ q≤u then digProd (p/q) * 729 else 0

def bill (p u v : ℕ) := ∑ q ∈ Ico 3 13, loss p u v q

theorem digit_cap (s y : ℕ) : chunk s y ≤ 9^s := by
  induction s generalizing y with
  | zero => exact le_rfl
  | succ s ih =>
    rw [chunk,pow_succ]
    exact Nat.mul_le_mul (ih _) (by omega)

theorem max_cost (p r c v q : ℕ) :
    allowance p r c v q ≤ 9 * digProd (p/q) * 729 := by
  apply Finset.sup_le
  intro y _
  split
  · exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by split <;> decide)) (digit_cap 3 y)
  · exact Nat.zero_le _

theorem fee (p r c u v q : ℕ) :
    allowance p r c v q ≤ allowance p r c u q + loss p u v q := by
  by_cases six : u=1 ∧ q=6
  · rw [loss,if_pos six]
    exact (max_cost _ _ _ _ _).trans (Nat.le_add_left _ _)
  rw [loss,if_neg six]
  apply Finset.sup_le
  intro y hy
  have b := le_sup (f := fun z =>
      if q*z % (10^3) = r then
        (if q*(p/q+1)=c*10^12 ∧ q*(10^3-z) ≤ u then 8 else 9) *
          digProd (p/q) * chunk 3 z else 0) hy
  change (if q*y % (10^3) = r then
      (if q*(p/q+1)=c*10^12 ∧ q*(10^3-y) ≤ u then 8 else 9) *
        digProd (p/q) * chunk 3 y else 0) ≤ allowance p r c u q at b
  refine le_trans ?_ (Nat.add_le_add_right b _)
  by_cases good : q*y % (10^3) = r
  · simp only [if_pos good]
    have cy : chunk 3 y ≤ 729 := digit_cap 3 y
    have py := Nat.mul_le_mul_left (digProd (p/q)) cy
    have yl := mem_range.mp hy
    have ql : q ≤ q*(10^3-y) := Nat.le_mul_of_pos_right q (by omega)
    split_ifs <;> first | omega | nlinarith only [py,Nat.zero_le (digProd (p/q) * chunk 3 y)]
  · simp only [if_neg good,Nat.zero_le]

theorem other_fee (p r u v q : ℕ) :
    other p r v q ≤ other p r u q + loss p u v q := by
  by_cases six : q=6 ∧ u=1
  · rw [loss,if_pos (And.symm six),other,other,if_pos six,zero_add]
    split
    · exact Nat.zero_le _
    · exact max_cost _ _ _ _ _
  rw [other,other,if_neg six]
  split
  · exact Nat.zero_le _
  · exact fee _ _ _ _ _ _

theorem limit {p u v : ℕ} (hu : u ≤ 12) (s : Finset ℕ) (lo : ∀ q ∈ s, 3 ≤ q) :
    ∑ q ∈ s, loss p u v q ≤ bill p u v := by
  have inc : s.filter (fun q => q < 13) ⊆ Ico 3 13 := by
    intro q hq
    obtain ⟨a,b⟩ := mem_filter.mp hq
    exact mem_Ico.mpr ⟨lo q a,b⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=loss p u v) inc (fun _ _ _ => Nat.zero_le _))
  rw [sum_filter]
  apply sum_le_sum
  intro q _
  split
  · exact le_rfl
  · rw [loss,if_neg (by omega),if_neg (by omega)]

theorem transfer {p r c u v S T : ℕ} (hu : u ≤ 12)
    (price : paired p r c v + bill p u v + S*9^14 ≤ paired p r c u + T*9^14)
    (guard : p/10^6=9799999 → r=998 → bill p u v + S*9^14 ≤ T*9^14)
    (h : tested p r c u S) : tested p r c v T := by
  rcases h with ⟨j,hj,d⟩|⟨rfl,a,b⟩
  · refine Or.inl ⟨j,hj,?_⟩
    let s := Ico 3 (B c*10^(j+3))
    have z := sum_le_sum (s:=s) (fun q _ => fee p r c u v q)
    rw [sum_add_distrib] at z
    have y := limit (p:=p) (v:=v) hu s (fun _ hq => (mem_Ico.mp hq).1)
    unfold s at z y
    omega
  · refine Or.inr ⟨rfl,a,?_⟩
    let s := (Ico 3 (10^7)).erase 14
    have z := sum_le_sum (s:=s) (fun q _ => other_fee p r u v q)
    rw [sum_add_distrib] at z
    have y := limit (p:=p) (v:=v) hu s (fun _ hq => (mem_Ico.mp (mem_of_mem_erase hq)).1)
    unfold s at z y
    have t : triple p r v + bill p u v + S*9^14 ≤ triple p r u + T*9^14 := by
      unfold triple
      split
      next h => have := guard h.1 h.2; omega
      next =>
        have x := fee p r 10 u v 14
        rw [loss,if_neg (by omega),if_neg (by omega)] at x
        omega
    omega

#print axioms fee
#print axioms transfer
end RecordPacking.Short.Fixed.Frontier.Link
