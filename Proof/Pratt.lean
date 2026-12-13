import ThinCover
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.IntegralDomain
import Mathlib.GroupTheory.OrderOfElement

namespace RecordPacking.Pratt
open Finset
set_option maxHeartbeats 1800000

def power (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, e => b^e % m
  | t+1,e => if e=0 then 1%m else
    let u := power b m t (e/2)
    u*u*(if e%2=1 then b else 1)%m

theorem power_ok (b m t e : ℕ) :
    (power b m t e : ZMod m) = (b : ZMod m)^e := by
  induction t generalizing e with
  | zero => rw [power,ZMod.natCast_mod,Nat.cast_pow]
  | succ t ih =>
    rw [power]
    split
    next h => rw [h,ZMod.natCast_mod,Nat.cast_one,pow_zero]
    next =>
      dsimp only
      rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,ih,← pow_add]
      split
      next h => rw [← pow_succ,show e/2+e/2+1=e by omega]
      next h => rw [Nat.cast_one,mul_one,show e/2+e/2=e by omega]

/-- Lucas's criterion via the order of a unit in the residue ring. -/
theorem lucas {p a : ℕ} (hp : 1<p) (pow : power a p 54 (p-1) = 1)
    (cert : ∀ q : ℕ, q.Prime → q ∣ p-1 → power a p 54 ((p-1)/q) ≠ 1) : p.Prime := by
  let _ : NeZero p := ⟨by omega⟩
  have eq : (a:ZMod p)^(p-1)=1 := by rw [← power_ok a p 54,pow,Nat.cast_one]
  have ord : orderOf (a:ZMod p)=p-1 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by omega) eq
    intro q hq hd e
    have r : (power a p 54 ((p-1)/q):ZMod p)=(1:ℕ) := by rw [power_ok,e,Nat.cast_one]
    have h := (ZMod.natCast_eq_natCast_iff' _ _ _).mp r
    have small : power a p 54 ((p-1)/q)<p := by
      rw [show 54=53+1 by decide,power]
      split <;> exact Nat.mod_lt _ (by omega)
    rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt hp] at h
    exact cert q hq hd h
  let u : (ZMod p)ˣ := Units.mkOfMulEqOne (a:ZMod p) ((a:ZMod p)^(p-2))
    (by rw [← pow_succ',show p-2+1=p-1 by omega]; exact eq)
  have s : orderOf u=p-1 := by
    rw [← orderOf_injective (Units.coeHom (ZMod p)) Units.val_injective]
    exact ord
  apply (Nat.prime_iff_card_units p).mpr
  exact le_antisymm (Nat.card_units_zmod_lt_sub_one hp) (s.symm.le.trans orderOf_le_card_univ)

#print axioms lucas
end RecordPacking.Pratt