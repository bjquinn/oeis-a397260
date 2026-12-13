import ElevenGrid

namespace RecordPacking.Eleven
open RecordPacking.Grid (vec tailweight table unfold_num)
open Finset Strips Short OMA.S_oeis_a397260 Inner Short.Fixed.Frontier
open DoubleGrid (len_cases)
open Uniform (lastBound lastBound_ok)

theorem big_eq (p : ℕ) (ok : ∀ a < 100, vec a < place 100) :
    whole p = ∑ r ∈ range 100, chargeAt p r * place r := by
  rw [whole,total_eq]
  simp only [chargeAt, sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [← mul_sum]
  have u := unfold_num (vec (q%100)) 100
  rw [Nat.div_eq_of_lt (ok _ (by omega)),zero_mul,add_zero] at u
  rw [u]


theorem read_check {p r t : ℕ} (hr : r < 100)
    (pass : check p t = true) : chargeAt p r < t := by
  obtain ⟨_,safe,bits⟩ := of_decide_eq_true pass
  have ok (a : ℕ) (h : a < 100) := (table a (mem_range.mpr h)).1
  have small (a : ℕ) (h : a < 100) (i : ℕ) (hi : i < 100) :=
    (table a (mem_range.mpr h)).2.1 i (mem_range.mpr hi)
  let g := fun i => chargeAt p i + (base/2-t)
  have hg (i : ℕ) (hi : i < 100) : g i < base := by
    have b : chargeAt p i ≤ 81*cover p := by
      rw [chargeAt,cover,total_eq,mul_sum]
      apply sum_le_sum
      intro q _
      rw [mul_comm 81]
      exact Nat.mul_le_mul_left _ (small _ (by omega) _ hi)
    exact lt_of_le_of_lt (Nat.add_le_add_right b _) safe
  rw [big_eq p ok,units,mul_sum,mul_sum,← sum_add_distrib] at bits
  simp only [← add_mul] at bits
  have e := read_and (m:=r) bits
  change (coeff (∑ i ∈ range 100, g i * place i) r &&&
      coeff (∑ i ∈ range 100, base/2 * place i) r)=0 at e
  rw [at_pos g _ _ hg hr,at_pos (fun _ => base/2) _ _ (fun _ _ => by decide) hr] at e
  have w := rejected (hg r hr) e
  unfold g at w
  omega



theorem enough {p q : ℕ} (hp : 2 ≤ p) (hq : q ∈ Ico 1 2000) :
    Wide p 6 (len 6) q ∧ upper p 6 (len 6) q ≤ high p q := by
  have lo := (mem_Ico.mp hq).1
  have hi := (mem_Ico.mp hq).2
  have a : q ≤ 2*10^(len 6 q) ∧ 10^(len 6 q) ≤ 10*q ∧ len 6 q ≤ 3 := by
    rw [len_cases hq]
    split
    · omega
    split <;> omega
  refine ⟨⟨by omega,a.1.trans (Nat.mul_le_mul_right _ hp)⟩,?_⟩
  have b : lead p (len 6 q) q ≤ lastBound p q (10^(len 6 q)) := by
    unfold lead
    apply Finset.sup_le
    intro x hx
    exact lastBound_ok lo a.2.1 (mem_Icc.mp hx).1 (mem_Icc.mp hx).2
  refine (Nat.mul_le_mul_right (9^(6-len 6 q-3)) b).trans_eq ?_
  rw [len_cases hq,high,if_neg (by omega : ¬q ≥ 2000)]
  by_cases h : q<10
  · simp only [if_pos h]; rfl
  simp only [if_neg h]
  by_cases u : q<100
  · simp only [if_pos u]; rfl
  simp only [if_neg u]; rfl


theorem priced {p r : ℕ} (hp : 2 ≤ p)
    (sz : ∀ i < 1000, bins (Ico 1 2000) (upper p 6 (len 6)) i ≤ 2^62) :
    charge (Ico 1 2000) (upper p 6 (len 6)) (weights r) ≤ chargeAt p (r%100) * 16 * 9 := by
  rw [charge_eq sz (bounded r),chargeAt,sum_mul,sum_mul]
  have h : (∑ q ∈ Ico 1 2000, upper p 6 (len 6) q * weights r (q%1000)) ≤
      ∑ q ∈ Ico 1 2000, unitPrice p q * coeff (vec (q%100)) (r%100) * 16 * 9 := by
    apply sum_le_sum
    intro q hq
    have u : high p q ≤ unitPrice p q * 16 := by unfold unitPrice; omega
    exact (Nat.mul_le_mul ((enough hp hq).2.trans u) (tailweight q r)).trans_eq (by ring)
  exact h.trans (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (le_refl _) (by decide))
    (fun _ _ _ => Nat.zero_le _))

#print axioms read_check
#print axioms priced
end RecordPacking.Eleven
