import PairGrid
namespace RecordPacking.Window
open Finset Short Strips OMA.S_oeis_a397260 Short.Fixed.Frontier.Link
set_option maxRecDepth 10000

theorem weight_ok {a y r t : ℕ} (hy : y<1000) (h : a*y%1000=r)
    (r8 : r%8≠0) (r5 : r%5≠0) (c : suffixOK a r t) : chunk 3 y ≤ t := by
  unfold suffixOK at c
  dsimp only at c
  split at c
  next bad =>
    rcases bad with h8|h5
    · have b := Nat.dvd_mul_right_of_dvd (show 8 ∣ a by omega) y
      omega
    · have b := Nat.dvd_mul_right_of_dvd (show 5 ∣ a by omega) y
      omega
  next =>
    obtain ⟨inv,h0,h1,h2,h3⟩ := c
    have rel : (a*inv4 a%1000)*y%1000 = (a*y%1000)*inv4 a%1000 := by
      rw [Nat.mod_mul_mod,Nat.mod_mul_mod,mul_right_comm]
    rw [inv,h] at rel
    have cases : y = r*inv4 a%1000/4 ∨ y = r*inv4 a%1000/4+250 ∨
        y = r*inv4 a%1000/4+500 ∨ y = r*inv4 a%1000/4+750 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact h0 h
    · exact h1 h
    · exact h2 h
    · exact h3 h

theorem general_term {p P q r c : ℕ} {f : ℕ → ℕ} (hp : p ∈ window P)
    (hq : q < 100000) (r8 : r%8≠0) (r5 : r%5≠0)
    (tab : ∀ a ∈ range 1000, suffixOK a r (f a)) :
    Short.Fixed.allowance p r c (skip p r c) q ≤ boundTerm P f q := by
  obtain ⟨l,u⟩ := mem_Ico.mp hp
  have h : digProd (p/q) ≤ peak 7 (P*1000000/q) (((P+1)*1000000-1)/q) :=
    peak_ok 7 (Nat.div_le_div_right l) (Nat.div_le_div_right (by omega))
  unfold Short.Fixed.allowance
  apply Finset.sup_le
  intro y hy
  have small := mem_range.mp hy
  split
  next e =>
    have b := weight_ok (a:=q%1000) small (by rw [Nat.mod_mul_mod]; exact e)
      r8 r5 (tab _ (mem_range.mpr (by omega)))
    have ub : (if q*(p/q+1)=c*10^12 ∧ q*(10^3-y) ≤ skip p r c then 8 else 9) ≤ (9:ℕ) := by
      split <;> decide
    have v := Nat.mul_le_mul (Nat.mul_le_mul ub h) b
    apply v.trans
    dsimp only [boundTerm]
    split
    next cond => rw [show f (q%1000)=0 by omega,mul_zero]
    next => exact le_rfl
  next => exact Nat.zero_le _

theorem last_digit {p P c r : ℕ} (hp : p ∈ window P) (edge : (P+1)*10^6=c*10^12)
    (near : 1000-r ≤ skip p r c) :
    Short.Fixed.allowance p r c (skip p r c) 1 ≤
      max (8*fast 13 ((P+1)*1000000-1)) (9*peak 7 (P*1000000) ((P+1)*1000000-2)) * chunk 3 r := by
  obtain ⟨l,u⟩ := mem_Ico.mp hp
  unfold Short.Fixed.allowance
  apply Finset.sup_le
  intro y hy
  have small := mem_range.mp hy
  split
  next e =>
    rw [one_mul,Nat.mod_eq_of_lt small] at e
    subst y
    rw [Nat.div_one,one_mul,one_mul]
    apply Nat.mul_le_mul_right
    by_cases eq : p+1=c*10^12
    · rw [if_pos ⟨eq,near⟩]
      apply le_max_of_le_left
      have i : p=(P+1)*1000000-1 := by omega
      rw [i]
      exact Nat.mul_le_mul_left _ (fast_bound _ _)
    rw [if_neg (fun h => eq h.1)]
    exact le_max_of_le_right (Nat.mul_le_mul_left _ (peak_ok 7 l (by omega)))
  next => exact Nat.zero_le _

#print axioms weight_ok
#print axioms general_term
#print axioms last_digit
end RecordPacking.Window
