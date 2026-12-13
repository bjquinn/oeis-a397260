import Moment
namespace RecordPacking.Smooth
open Finset

theorem tau26 {n : ℕ} (hn : 0 < n) (hu : n ≤ 10^26) (h5 : ¬5 ∣ n) :
    n.divisors.card < 2100000 := by
  let b : ℕ := 0
  have hb : b < 2 := by exact Nat.zero_lt_succ _
  have h4 : b=1 → ¬4 ∣ n := by unfold b; omega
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
  have eqtau : n.divisors.card ^ 11 =
      (∏ p ∈ small, (n.factorization p + 1)^11) *
      (∏ p ∈ big, (n.factorization p + 1)^11) := by
    rw [tau,prod_union disj,mul_pow,prod_pow,prod_pow]
  have eqn : n^2 = (∏ p ∈ small, (p^n.factorization p)^2) *
      (∏ p ∈ big, (p^n.factorization p)^2) := by
    calc
      n^2 = (∏ p ∈ all, p ^ n.factorization p)^2 := congrArg (fun z : ℕ => z^2) prime
      _ = _ := by rw [prod_union disj,mul_pow,prod_pow,prod_pow]
  have limit (p : ℕ) (hp : p ∈ small) :
      2*(n.factorization p+1)^11 ≤ (p^n.factorization p)^2 * mult b p := by
    apply factor b p _ hb hp
    · rintro rfl
      exact Nat.factorization_eq_zero_of_not_dvd h5
    · rintro e rfl
      by_contra! t
      exact h4 e (dvd_trans (pow_dvd_pow 2 (by omega : 2 ≤ n.factorization 2)) (Nat.ordProj_dvd n 2))
    · exact Nat.factorization_eq_zero_of_not_prime _
  have rest (p : ℕ) (hp : p ∈ big) : (n.factorization p+1)^11 ≤ (p^n.factorization p)^2 := by
    obtain ⟨mem,ns⟩ := mem_sdiff.mp hp
    have lo := (Nat.prime_of_mem_primeFactors mem).two_le
    unfold small at ns
    rw [mem_Ico] at ns
    exact other _ _ (by omega)
  have u := prod_le_prod' limit
  have v := prod_le_prod' rest
  rw [prod_mul_distrib,prod_const,prod_mul_distrib] at u
  have major : 2^small.card * n.divisors.card^11 ≤ n^2 * ∏ p ∈ small, mult b p := by
    rw [eqtau,eqn,← mul_assoc]
    exact (Nat.mul_le_mul u v).trans_eq (by ring)
  have cap : (10^26)^2 * (∏ p ∈ small, mult 0 p) < 2^small.card * (2100000:ℕ)^11 := by decide +kernel
  by_contra! hh
  exact (not_le_of_gt cap) ((Nat.mul_le_mul_left (2^small.card) (Nat.pow_le_pow_left hh 11)).trans
    (major.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu 2))))


#print axioms tau26
end RecordPacking.Smooth
