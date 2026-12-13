import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace RecordPacking.Smooth
open Finset

/-- Twice the local upper multiplier for the eleventh moment.
Mode 1 has at most one factor of two. Both modes exclude five. -/
def mult (b p : ℕ) : ℕ :=
  if p=2 then (if b=1 then 1024 else 1048576) else
  if p=3 then 14885 else
  if p=7 then 148 else
  if p=11 then 34 else
  if p=13 then 25 else
  if p=17 then 15 else
  if p=19 then 12 else
  if p=23 then 8 else
  if p=29 ∨ p=31 then 5 else
  if p=37 ∨ p=41 ∨ p=43 then 3 else 2

def ceiling (b : ℕ) := if b=1 then 87407 else 164139
def small := Ico (2:ℕ) 46

set_option maxHeartbeats 2400000 in
theorem table : ∀ b ∈ range 2, ∀ p ∈ small, Nat.Prime p → ∀ e ∈ range 8,
    (p=5 → e=0) → (b=1 → p=2 → e≤1) →
    2*(e+1)^11 ≤ (p^e)^2 * mult b p := by decide +kernel

theorem numbers : ∀ b ∈ range 2,
    (10^20)^2 * (∏ p ∈ small, mult b p) < 2^small.card * (ceiling b)^11 := by decide +kernel

theorem successive (e : ℕ) (h : 7 ≤ e) : (e+2)^11 ≤ 4*(e+1)^11 := by
  have v := Nat.pow_le_pow_left (show 8*(e+2) ≤ 9*(e+1) by omega) 11
  rw [mul_pow,mul_pow] at v
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8^11)
  exact v.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by decide))

theorem factor (b p e : ℕ) (hb : b < 2) (hp : p ∈ small) (h5 : p=5 → e=0)
    (ht : b=1 → p=2 → e≤1) (h0 : ¬ p.Prime → e=0) :
    2*(e+1)^11 ≤ (p^e)^2 * mult b p := by
  by_cases pr : p.Prime
  · induction e with
    | zero =>
      exact table b (mem_range.mpr hb) p hp pr 0 (by decide) (by simp) (by simp)
    | succ e ih =>
      by_cases he : e+1 < 8
      · exact table b (mem_range.mpr hb) p hp pr _ (mem_range.mpr he) h5 ht
      have a := ih (fun x => by have := h5 x; omega)
        (fun u v => by have := ht u v; omega) (fun h => (h pr).elim)
      have h4 : 4 ≤ p^2 := Nat.pow_le_pow_left pr.two_le 2
      calc
        _ ≤ 2 * (4 * (e+1)^11) := Nat.mul_le_mul_left _ (successive e (by omega))
        _ = 4 * (2*(e+1)^11) := by ring
        _ ≤ p^2 * ((p^e)^2 * mult b p) := Nat.mul_le_mul h4 a
        _ = _ := by rw [pow_succ p e]; ring
  rw [h0 pr]
  have z : ∀ b ∈ range 2, ∀ p ∈ small, 2 ≤ mult b p := by decide +kernel
  simpa using z b (mem_range.mpr hb) p hp

theorem other (p e : ℕ) (hp : 46 ≤ p) : (e+1)^11 ≤ (p^e)^2 := by
  have v := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=e)) 11
  have u : 2^11 ≤ p^2 := (show 2^11 ≤ (46:ℕ)^2 by decide).trans (Nat.pow_le_pow_left hp 2)
  rw [← pow_mul, mul_comm e 11, pow_mul] at v
  exact v.trans ((Nat.pow_le_pow_left u e).trans_eq (by rw [← pow_mul, mul_comm, pow_mul]))
end RecordPacking.Smooth
