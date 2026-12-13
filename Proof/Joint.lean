import Blocks

/-! The simultaneous digit estimate for the exceptional ending 998. -/
namespace RecordPacking
open Finset OMA.S_oeis_a397260

/-- Appending a decimal digit v to x, how much can 5x+4 grow?
The last digit in 5x+4 is either 4 or 9. -/
theorem five_extend {x v : ℕ} (hx : 9 ≤ x) (hv : v < 10) :
    digProd (5*(x*10+v)+4) ≤ 9*digProd (5*x+4) := by
  let z := x / 2
  let r := x % 2 * 5
  have hz : 0 < z := by unfold z; omega
  have hr : r ≤ 5 := by unfold r; omega
  have eq : 5*x = z*10+r := by unfold z r; omega
  rw [show 5*(x*10+v)+4 = (z*10+(r+v/2))*10 + (5*v%10+4) by omega,
      show 5*x+4 = z*10+(r+4) by omega,
      digProd_append (by positivity) (by omega), digProd_append hz (by omega),
      digProd_append hz (by omega)]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))

/-- At the first non-nine digit the two contributions are either at
most 64+16 or at most 56+32, in units of a power of 9. -/
theorem five_first (t v : ℕ) (hv : v ≤ 8) :
    8*digProd ((10*10^t-1)*10+v) + digProd (5*((10*10^t-1)*10+v)+4) ≤
      88*9^(t+1) := by
  have ht : 0 < 10^t := by positivity
  have hz : 0 < 5*10^t-1 := by omega
  rw [show 5*((10*10^t-1)*10+v)+4 =
      ((5*10^t-1)*10+(5+v/2))*10+(5*v%10+4) by omega,
    digProd_append (show 0 < 10*10^t-1 by omega) (by omega),
    digProd_append (by positivity) (by omega),
    digProd_append hz (by omega), nines 10 t (by decide), nines 5 t (by decide),
    show digProd (10-1)=9 by decide, show digProd (5-1)=4 by decide]
  have b : 8*(v*9) + (5*v%10+4)*((5+v/2)*4) ≤ 88*9 := by
    by_cases h : v = 8
    · subst v; decide
    · have a : (5*v%10+4)*((5+v/2)*4) ≤ 9*(8*4) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
  convert Nat.mul_le_mul_right (9^t) b using 1 <;> ring

theorem joint_core (t x : ℕ) (hl : 9*10^t ≤ x) (hu : x+1 < 10*10^t) :
    8*digProd x + digProd (5*x+4) ≤ 88*9^t := by
  induction t generalizing x with
  | zero => simp at hl hu; omega
  | succ t ih =>
    rw [pow_succ] at hl hu
    have ht : 0 < 10^t := by positivity
    let y := x / 10
    let v := x % 10
    have hv : v < 10 := Nat.mod_lt _ (by decide)
    have hy : 9*10^t ≤ y := by unfold y; omega
    have eq : x = y*10+v := (Nat.div_add_mod' x 10).symm
    rw [eq]
    by_cases h : y = 10*10^t-1
    · rw [h]
      exact five_first t v (by omega)
    have hx := ih y hy (by omega)
    have d := five_extend (x := y) (v := v) (by omega) hv
    rw [digProd_append (by omega) hv, pow_succ]
    have b : v * digProd y ≤ 9 * digProd y := Nat.mul_le_mul_right _ (by omega)
    omega

/-- In particular this covers all ordinary m with initial 9,998...
or 9,999... and whose final three digits are 998. -/
theorem joint_bound {t m : ℕ} (hl : 9*10^(t+1) ≤ m) (hu : m+2 < 10*10^(t+1))
    (he : m%10=8) : digProd m + digProd (m/2) ≤ 88*9^t := by
  rw [pow_succ] at hl hu
  have ht : 0 < 10^t := by positivity
  have eq : m = m/10*10+8 := by omega
  rw [show m/2=5*(m/10)+4 by omega]
  have d := digProd_append (show 0 < m/10 by omega) (show 8<10 by decide)
  rw [← eq] at d
  rw [d]
  exact joint_core _ _ (by omega) (by omega)


/-- The middle block is strictly below the all-nine word. -/
theorem missing_nine {x d : ℕ} (k : ℕ) (hx : 0 < x)
    (hi : d / 10^k = x) (short : d+1 < (x+1)*10^k) :
    9*digProd d ≤ 8*digProd x*9^k := by
  induction k generalizing d with
  | zero => simp at hi short; omega
  | succ k ih =>
    rw [pow_succ' 10, ← Nat.div_div_eq_div_mul] at hi
    rw [pow_succ 10, ← Nat.mul_assoc] at short
    have hp : 0 < d/10 := hx.trans_le (hi.ge.trans (Nat.div_le_self _ _))
    have step := digProd_append hp (Nat.mod_lt d (by decide : 0 < 10))
    rw [Nat.div_add_mod' d 10] at step
    have b := digProd_suffix_bound (d/10) k
    rw [hi] at b
    rw [step,pow_succ]
    by_cases h : d % 10 ≤ 8
    · have e := Nat.mul_le_mul h b
      linarith only [e]
    · have e := ih hi (by omega)
      rw [show d%10=9 by omega]
      linarith only [e]

/-- For the last prefix before a boundary, an ending giving too small
an offset forces a strict loss in the middle block. -/
theorem offset_save {x d q e k s : ℕ} (hx : 0 < x) (hd : 10^s ≤ d)
    (preH : d / 10^(s+k) = x)
    (ordinary : q*d+e < q*((x+1)*10^(s+k)))
    (ending : q*(10^s - d%10^s) ≤ e) :
    9*digProd d ≤ 8*digProd x*chunk s (d%10^s)*9^k := by
  have h := (Nat.add_le_add_left ending (q*d)).trans_lt ordinary
  rw [← Nat.mul_add] at h
  have v := Nat.lt_of_mul_lt_mul_left h
  have short : d/10^s+1 < (x+1)*10^k := by
    apply Nat.lt_of_mul_lt_mul_right (a := 10^s)
    rw [Nat.succ_mul, show (x+1)*10^k*10^s = (x+1)*10^(s+k) by ring]
    have t := Nat.div_add_mod' d (10^s)
    have p := Nat.mod_lt d (show 0 < 10^s by positivity)
    omega
  rw [pow_add, ← Nat.div_div_eq_div_mul] at preH
  have b := Nat.mul_le_mul_right (chunk s (d%10^s)) (missing_nine k hx preH short)
  rw [chunk_spec s d hd]
  linarith only [b]


end RecordPacking
