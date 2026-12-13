import WindowGrid
namespace RecordPacking.Window
open Finset Short Strips OMA.S_oeis_a397260 Short.Fixed Short.Fixed.Frontier.Link

theorem suffix {a y : ℕ} (ha : a<1000) (hy : y<1000) (h : a*y%1000=798) :
    chunk 3 y ≤ weight a := by
  have chk := tab a (mem_range.mpr ha)
  unfold checked at chk
  dsimp only at chk
  split at chk
  next bad =>
    rcases bad with h4|h5
    · have b := Nat.dvd_mul_right_of_dvd (show 4 ∣ a by omega) y
      omega
    · have b := Nat.dvd_mul_right_of_dvd (show 5 ∣ a by omega) y
      omega
  next =>
    obtain ⟨inv,h0,h1⟩ := chk
    have rel : (a*inverse a%1000)*y%1000 = (a*y%1000)*inverse a%1000 := by
      rw [Nat.mod_mul_mod,Nat.mod_mul_mod,mul_right_comm]
    rw [inv,h] at rel
    have cases : y = inverse a*399%500 ∨ y = inverse a*399%500+500 := by omega
    rcases cases with rfl|rfl
    · exact h0 h
    · exact h1 h

theorem peak_ok (k : ℕ) {x u v : ℕ} (lo : u≤x) (hi : x≤v) :
    digProd x ≤ peak k u v := by
  induction k generalizing x u v with
  | zero => exact (simple_bound x).trans (max_le_max_left _ hi)
  | succ k ih =>
    have last (eq : x/10=v/10) := (same_tens hi eq).trans (fast_bound 13 v)
    rw [peak]
    split
    · exact last (by omega)
    next =>
      by_cases h : x/10=v/10
      · exact le_max_of_le_left (last h)
      have b := digProd_suffix_bound x 1
      rw [pow_one,pow_one,mul_comm] at b
      exact le_max_of_le_right (b.trans (Nat.mul_le_mul_left 9
        (ih (u:=u/10) (v:=v/10-1) (by omega) (by omega))))

set_option maxRecDepth 10000 in
theorem term_bound {p q : ℕ} (hp : p ∈ window 7999999)
    (hq : q < 100000) : Short.Fixed.allowance p 798 8 (skip p 798 8) q ≤ term q := by
  obtain ⟨l,u⟩ := mem_Ico.mp hp
  have h : digProd (p/q) ≤ peak 7 (7999999000000/q) (7999999999999/q) :=
    peak_ok 7 (Nat.div_le_div_right l) (Nat.div_le_div_right (by omega))
  unfold Short.Fixed.allowance
  apply Finset.sup_le
  intro y hy
  have small := mem_range.mp hy
  split
  next e =>
    have b := suffix (a:=q%1000) (y:=y) (by omega) small
      (by rw [Nat.mod_mul_mod]; exact e)
    have ub : (if q*(p/q+1)=8*10^12 ∧ q*(10^3-y) ≤ skip p 798 8 then 8 else 9) ≤ (9:ℕ) := by
      split <;> decide
    have v := Nat.mul_le_mul (Nat.mul_le_mul ub h) b
    apply v.trans
    dsimp only [term]
    split
    next cond =>
      rw [show weight (q%1000)=0 by omega,mul_zero]
    next => exact le_rfl
  next => exact Nat.zero_le _

#print axioms suffix
#print axioms peak_ok
#print axioms term_bound
end RecordPacking.Window
