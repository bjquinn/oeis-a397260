import LongMask
import RangeSound
namespace RecordPacking.Grid
open Finset Strips Short OMA.S_oeis_a397260

theorem unfold_num (x n : ℕ) :
    (∑ i ∈ range n, coeff x i * place i) + x / place n * place n = x := by
  induction n with
  | zero => simp [place_eq]
  | succ n ih =>
    have step : x / place (n+1) = x / place n / base := by
      rw [Nat.div_div_eq_div_mul, place_step, mul_comm]
    rw [sum_range_succ,step,place_step,add_assoc]
    have e := Nat.mod_add_div (x/place n) base
    rw [coeff,show x/place n/base*(base*place n)=base*(x/place n/base)*place n by ring,
        ← add_mul,e]
    exact ih

def big (f : ℕ → ℕ) (p : ℕ) := total (fun q => highCost p q * f (q%100)) 1 10
def bound (p : ℕ) := total (highCost p) 1 10

def worth (f : ℕ → ℕ) (p r : ℕ) :=
  ∑ q ∈ Ico 1 1025, highCost p q * coeff (f (q%100)) r

theorem big_eq (f : ℕ → ℕ) (p : ℕ) (ok : ∀ a < 100, f a < place 100) :
    big f p = ∑ r ∈ range 100, worth f p r * place r := by
  rw [big,total_eq]
  simp only [worth, sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [← mul_sum]
  have u := unfold_num (f (q%100)) 100
  rw [Nat.div_eq_of_lt (ok _ (by omega)),zero_mul,add_zero] at u
  rw [u]

def check (f : ℕ → ℕ) (p t : ℕ) : Bool :=
  decide (t ≤ base/2 ∧ 81*bound p + (base/2-t) < base ∧
    ((big f p+(base/2-t)*repunit 100) &&& (base/2*repunit 100)) = 0)

theorem read_check {f : ℕ → ℕ} {p r t : ℕ} (hr : r < 100)
    (ok : ∀ a < 100, f a < place 100)
    (small : ∀ a < 100, ∀ i < 100, coeff (f a) i ≤ 81)
    (pass : check f p t = true) : worth f p r < t := by
  obtain ⟨_,safe,bits⟩ := of_decide_eq_true pass
  let g := fun i => worth f p i + (base/2-t)
  have hg (i : ℕ) (hi : i < 100) : g i < base := by
    have b : worth f p i ≤ 81*bound p := by
      rw [worth,bound,total_eq,mul_sum]
      apply sum_le_sum
      intro q _
      rw [mul_comm 81]
      exact Nat.mul_le_mul_left _ (small _ (by omega) _ hi)
    exact lt_of_le_of_lt (Nat.add_le_add_right b _) safe
  rw [big_eq f p ok,units,mul_sum,mul_sum,← sum_add_distrib] at bits
  simp only [← add_mul] at bits
  have e := read_and (m:=r) bits
  change (coeff (∑ i ∈ range 100, g i * place i) r &&&
      coeff (∑ i ∈ range 100, base/2 * place i) r)=0 at e
  rw [at_pos g _ _ hg hr,at_pos (fun _ => base/2) _ _ (fun _ _ => by decide) hr] at e
  have w := rejected (hg r hr) e
  unfold g at w
  omega

#print axioms read_check
end RecordPacking.Grid
