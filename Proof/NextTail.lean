import NextGrid

namespace RecordPacking.Quarter.Next
open Finset OMA.S_oeis_a397260 Strips

theorem counts {n : ℕ} (hn : 0<n) :
    1000^small.card * n.divisors.card^4 ≤ n * ∏ p ∈ small, mult 0 p := by
  let b : ℕ := 0
  have hb : b<2 := by decide
  have h5 : b=1 → ¬ 5 ∣ n := by simp [b]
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
  exact major

def extra (d t x : ℕ) := if x<d then Short.fast 4 x-t else 0

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

theorem small1 : total (extra 4000 375) 1 12 = 158833 := by decide +kernel
theorem small2 : total (extra 5000 550) 1 13 = 220088 := by decide +kernel
theorem small3 : total (extra 8000 1200) 1 13 = 415542 := by decide +kernel
theorem small4 : total (extra 2000 0) 1 11 = 184320 := by decide +kernel

theorem cap {m M N : ℕ} (hm : 0<m) (hi : m≤M)
    (h : M * (∏ p ∈ small, mult 0 p) < 1000^small.card * (N+1)^4) :
    m.divisors.card ≤ N := by
  by_contra! bad
  exact (not_le_of_gt h) ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bad 4)).trans
    ((counts hm).trans (Nat.mul_le_mul_right _ hi)))

theorem mass_cap {m Q d t k : ℕ} (hm : 0<m) (hu : m<d*Q)
    (hd : d≤1+2^k) (h : d≤100000) :
    (∑ x ∈ m.divisors.filter (fun x => x*Q≤m), digProd x) ≤
      t*m.divisors.card + total (extra d t) 1 k := by
  let s := m.divisors.filter (fun x => x*Q≤m)
  have lim (x : ℕ) (hx : x∈s) : x<d :=
    Nat.lt_of_mul_lt_mul_right ((mem_filter.mp hx).2.trans_lt hu)
  have part (x : ℕ) (hx : x∈s) : digProd x ≤ t + extra d t x := by
    have bd := lim x hx
    rw [extra,if_pos bd,fast_eq (by omega : x<10^(4+1))]
    omega
  have big : s ⊆ Ico 1 (1+2^k) := by
    intro x hx
    exact mem_Ico.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hx).1).1 hm,
      (lim x hx).trans_le hd⟩
  have u := sum_le_sum part
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm] at u
  rw [total_eq]
  exact u.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _)))
    (sum_le_sum_of_subset_of_nonneg big (fun _ _ _ => Nat.zero_le _)))

theorem small_divisors {m p : ℕ} (hm : 0<m) (hu : m<16000000) (ep : m/100000=p) :
    (∑ d ∈ m.divisors.filter (fun d => d*2000 ≤ m), digProd d) ≤ reserveAt p := by
  unfold reserveAt
  split
  · have b := mass_cap (d:=4000) (t:=375) (k:=12) (Q:=2000) hm (by omega) (by decide) (by decide)
    have cnt := cap (M:=8000000) (N:=455) hm (by omega) (by decide +kernel)
    rw [small1] at b
    omega
  split
  · have b := mass_cap (d:=5000) (t:=550) (k:=13) (Q:=2000) hm (by omega) (by decide) (by decide)
    have cnt := cap (M:=10000000) (N:=480) hm (by omega) (by decide +kernel)
    rw [small2] at b
    omega
  · have b := mass_cap (d:=8000) (t:=1200) (k:=13) (Q:=2000) hm (by omega) (by decide) (by decide)
    have cnt := cap (M:=16000000) (N:=540) hm (by omega) (by decide +kernel)
    rw [small3] at b
    omega

#print axioms counts
#print axioms mass_cap
#print axioms small_divisors
end RecordPacking.Quarter.Next
