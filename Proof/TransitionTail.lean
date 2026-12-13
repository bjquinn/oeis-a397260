import DivisorCap
import Records

namespace RecordPacking.Smooth
open Finset OMA.S_oeis_a397260

theorem transition_tail {n l b : ℕ} (hn : 0 < n)
    (h : n < 10^(l+7)) (hl : l ≤ 13) (hb : b < 2)
    (h5 : n%1000 % 5 ≠ 0) (h4 : b=1 → n%1000 % 4 ≠ 0) :
    (∑ d ∈ n.divisors.filter (fun d => d*10^7 ≤ n), digProd d) < ceiling b * 9^l := by
  have mx := Nat.pow_le_pow_right (by decide : 0 < 10) (show l+7 ≤ 20 by omega)
  rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 1000)] at h5
  have z : ¬5 ∣ n := fun a => h5 (Nat.mod_eq_zero_of_dvd a)
  have t : b=1 → ¬4 ∣ n := by
    intro e a
    apply h4 e
    rw [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 1000)]
    exact Nat.mod_eq_zero_of_dvd a
  have card := tau_bound hn (h.le.trans mx) hb z t
  let S := n.divisors.filter (fun d => d*10^7 ≤ n)
  have lim (d : ℕ) (hd : d ∈ S) : digProd d ≤ 9^l := by
    have small : d < 10^l := by
      apply Nat.lt_of_mul_lt_mul_right (a:=10^7)
      rw [← pow_add]
      exact (mem_filter.mp hd).2.trans_lt h
    have v := digProd_suffix_bound d l
    rwa [Nat.div_eq_of_lt small,show digProd 0=1 by decide,one_mul] at v
  have sub : S.card ≤ n.divisors.card := card_le_card (filter_subset _ _)
  calc
    _ ≤ ∑ _d ∈ S, 9^l := sum_le_sum lim
    _ = S.card * 9^l := by rw [sum_const,smul_eq_mul]
    _ < _ := Nat.mul_lt_mul_of_pos_right (sub.trans_lt card) (by positivity)
#print axioms transition_tail
end RecordPacking.Smooth
