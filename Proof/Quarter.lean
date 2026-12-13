import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace RecordPacking.Quarter
open Finset

def mult (b p : ℕ) : ℕ :=
  if p=2 then 40500 else
  if p=3 then 9482 else
  if p=5 ∧ b=0 then 3240 else
  if p=7 then 2286 else
  if p=11 then 1455 else
  if p=13 then 1231 else 1000
def small := Ico (2:ℕ) 16

set_option maxHeartbeats 1000000 in
theorem table : ∀ b ∈ range 2, ∀ p ∈ small, Nat.Prime p → ∀ e ∈ range 6,
    (b=1 → p=5 → e=0) → 1000*(e+1)^4 ≤ p^e * mult b p := by decide +kernel

theorem successive (e : ℕ) (h : 5 ≤ e) : (e+2)^4 ≤ 2*(e+1)^4 := by
  have v := Nat.pow_le_pow_left (show 6*(e+2) ≤ 7*(e+1) by omega) 4
  rw [mul_pow,mul_pow] at v
  omega

theorem factor (b p e : ℕ) (hb : b < 2) (hp : p ∈ small)
    (h5 : b=1 → p=5 → e=0) (h0 : ¬p.Prime → e=0) :
    1000*(e+1)^4 ≤ p^e * mult b p := by
  by_cases pr : p.Prime
  · induction e with
    | zero => exact table b (mem_range.mpr hb) p hp pr 0 (by decide) (by simp)
    | succ e ih =>
      by_cases he : e+1 < 6
      · exact table b (mem_range.mpr hb) p hp pr _ (mem_range.mpr he) h5
      have a := ih (fun x y => by have := h5 x y; omega) (fun h => (h pr).elim)
      calc
        _ ≤ 1000 * (2 * (e+1)^4) := Nat.mul_le_mul_left _ (successive e (by omega))
        _ = 2 * (1000*(e+1)^4) := by ring
        _ ≤ p * (p^e * mult b p) := Nat.mul_le_mul pr.two_le a
        _ = _ := by rw [pow_succ p e]; ring
  rw [h0 pr]
  have z : ∀ b ∈ range 2, ∀ p ∈ small, 1000 ≤ mult b p := by decide +kernel
  simpa using z b (mem_range.mpr hb) p hp

theorem other (p e : ℕ) (hp : 16 ≤ p) : (e+1)^4 ≤ p^e := by
  have v := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=e)) 4
  rw [← pow_mul, mul_comm e 4, pow_mul] at v
  exact v.trans (Nat.pow_le_pow_left hp e)

def ceiling (b : ℕ) := if b=0 then 421 else 321
theorem numbers : ∀ b ∈ range 2,
    6000000 * (∏ p ∈ small, mult b p) < 1000^small.card * (ceiling b)^4 := by decide +kernel

theorem tau_bound {n b : ℕ} (hn : 0 < n) (hu : n ≤ 6000000)
    (hb : b < 2) (h5 : b=1 → ¬ 5 ∣ n) :
    n.divisors.card < ceiling b := by
  let big := n.primeFactors \ small
  let all := small ∪ big
  have disj : Disjoint small big := by
    exact disjoint_left.mpr fun p hp hg => (mem_sdiff.mp hg).2 hp
  have sub : n.primeFactors ⊆ all := by
    intro p hp
    simp only [all,big,mem_union,mem_sdiff]
    by_cases h : p ∈ small <;> simp [h,hp]
  have outs (p : ℕ) (h : p ∉ n.primeFactors) : n.factorization p = 0 := by
    by_cases hp : p.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd fun he =>
        h (Nat.mem_primeFactors.mpr ⟨hp,he,hn.ne'⟩)
    exact Nat.factorization_eq_zero_of_not_prime _ hp
  have tau : n.divisors.card = ∏ p ∈ all, (n.factorization p + 1) := by
    rw [Nat.card_divisors hn.ne']
    exact prod_subset sub (fun p _ h => by rw [outs p h,zero_add])
  have prime : n = ∏ p ∈ all, p ^ n.factorization p :=
    (Nat.prod_primeFactors_pow_factorization hn.ne').trans
      (prod_subset sub (fun p _ h => by rw [outs p h,pow_zero]))
  have eqtau : n.divisors.card ^ 4 =
      (∏ p ∈ small, (n.factorization p + 1)^4) *
      (∏ p ∈ big, (n.factorization p + 1)^4) := by
    rw [tau,prod_union disj,mul_pow,prod_pow,prod_pow]
  have eqn : n = (∏ p ∈ small, p^n.factorization p) *
      (∏ p ∈ big, p^n.factorization p) := by
    rw [← prod_union disj]
    exact prime
  have limit (p : ℕ) (hp : p ∈ small) :
      1000*(n.factorization p+1)^4 ≤ p^n.factorization p * mult b p := by
    apply factor b p _ hb hp
    · rintro a rfl
      exact Nat.factorization_eq_zero_of_not_dvd (h5 a)
    · exact Nat.factorization_eq_zero_of_not_prime _
  have rest (p : ℕ) (hp : p ∈ big) : (n.factorization p+1)^4 ≤ p^n.factorization p := by
    obtain ⟨mem,ns⟩ := mem_sdiff.mp hp
    have lo := (Nat.prime_of_mem_primeFactors mem).two_le
    unfold small at ns
    rw [mem_Ico] at ns
    exact other _ _ (by omega)
  have u := prod_le_prod' limit
  have v := prod_le_prod' rest
  rw [prod_mul_distrib,prod_const,prod_mul_distrib] at u
  have major : 1000^small.card * n.divisors.card^4 ≤ n * ∏ p ∈ small, mult b p := by
    conv_lhs => rw [eqtau,← mul_assoc]
    conv_rhs => lhs; rw [eqn]
    exact (Nat.mul_le_mul u v).trans_eq (by ring)
  have cap := numbers b (mem_range.mpr hb)
  by_contra! hh
  exact (not_le_of_gt cap) ((Nat.mul_le_mul_left (1000^small.card) (Nat.pow_le_pow_left hh 4)).trans
    (major.trans (Nat.mul_le_mul_right _ hu)))

#print axioms tau_bound
end RecordPacking.Quarter
