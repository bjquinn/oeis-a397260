import Pratt
namespace RecordPacking.Pratt
open Finset OMA.S_oeis_a397260
set_option maxHeartbeats 2100000

inductive Chain where
  | one
  | mul (p e a : ℕ) (prev tail : Chain)

namespace Chain

def value : Chain → ℕ
  | one => 1
  | mul p e _ _ t => p^e*t.value

def roots (p a : ℕ) : Chain → Bool
  | one => true
  | mul q _ _ _ t => power a p 54 ((p-1)/q) != 1 && roots p a t

def valid : Chain → Bool
  | one => true
  | mul p _ a u t =>
    (p==2 || (decide (1<p) && u.value==p-1 && u.valid && power a p 54 (p-1)==1 &&
      u.roots p a)) && t.valid

def primes : Chain → List ℕ
  | one => []
  | mul p _ _ _ t => p :: t.primes

theorem roots_ok {p a q : ℕ} (hq : q.Prime) (t : Chain) (checked : t.valid=true)
    (test : t.roots p a=true) (hd : q ∣ t.value)
    (prime : ∀ r : ℕ, r ∈ t.primes → r.Prime) :
    power a p 54 ((p-1)/q) ≠ 1 := by
  induction t with
  | one => exact False.elim (hq.not_dvd_one hd)
  | mul r e b u v ih1 ih2 =>
    rw [value] at hd
    simp only [roots,Bool.and_eq_true,bne_iff_ne] at test
    rw [valid,Bool.and_eq_true] at checked
    rcases hq.dvd_mul.mp hd with h|h
    · have pr := prime r (by simp [primes])
      rw [(Nat.prime_dvd_prime_iff_eq hq pr).mp (hq.dvd_of_dvd_pow h)]
      exact test.1
    exact ih2 checked.2 test.2 h (fun z hz => prime z (by simp [primes,hz]))

theorem prime_list (t : Chain) (h : t.valid=true) :
    ∀ p ∈ t.primes, p.Prime := by
  induction t with
  | one => simp [primes]
  | mul p e a u v ih1 ih2 =>
    rw [valid,Bool.and_eq_true] at h
    intro r hr
    rw [primes,List.mem_cons] at hr
    rcases hr with eq|mem
    · subst r
      have hh := h.1
      simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hh
      rcases hh with rfl|⟨⟨⟨⟨hp,val⟩,hu⟩,pow⟩,test⟩
      · exact Nat.prime_two
      apply lucas hp pow
      intro q hq hd
      rw [← val] at hd
      exact roots_ok hq u hu test hd (ih1 hu)
    exact ih2 h.2 _ mem

def enumeration : Chain → List ℕ
  | one => [1]
  | mul p e _ _ t =>
    t.enumeration.flatMap (fun x => (List.range (e+1)).map (fun i => p^i*x))

theorem factor_mem {n : ℕ} (t : Chain) (h : t.valid=true) (hd : n ∣ t.value) :
    n ∈ t.enumeration := by
  induction t generalizing n with
  | one =>
    rw [value] at hd
    rw [Nat.eq_one_of_dvd_one hd,enumeration]
    simp
  | mul p e a u v ih1 ih2 =>
    have prime := prime_list _ h p (by simp [primes])
    rw [valid,Bool.and_eq_true] at h
    rw [value] at hd
    obtain ⟨x,y,hx,hy,eq⟩ := (Nat.dvd_mul.mp hd)
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow prime).mp hx
    rw [enumeration,List.mem_flatMap]
    exact ⟨y,ih2 h.2 hy,List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),eq⟩⟩

def charge (t : Chain) := (t.enumeration.map (Short.fast 16)).sum

theorem sum_le (l : List ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ l.toFinset, f i) ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases h : a ∈ l.toFinset
    · rw [insert_eq_of_mem h]
      exact ih.trans (Nat.le_add_left _ _)
    rw [sum_insert h]
    exact Nat.add_le_add_left ih _

theorem charge_ok (t : Chain) (h : t.valid=true) : A t.value ≤ t.charge := by
  have sub : t.value.divisors ⊆ t.enumeration.toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (factor_mem t h (Nat.mem_divisors.mp hi).1)
  have hs : A t.value ≤ ∑ i ∈ t.value.divisors, Short.fast 16 i :=
    sum_le_sum (fun i _ => Short.fast_bound 16 i)
  have z := sum_le_sum_of_subset_of_nonneg (f:=Short.fast 16) sub (fun _ _ _ => Nat.zero_le _)
  exact (hs.trans z).trans (sum_le t.enumeration _)

#print axioms charge_ok
end Chain
end RecordPacking.Pratt