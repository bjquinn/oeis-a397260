import FullProof
namespace RecordPacking.Certified
open Finset OMA.S_oeis_a397260

/-- The 24 short targets. We use direct block estimates. -/
def H1 : Prop :=
    (∀ k : ℕ, k < 6 → IsRecord (8*10^k-2)) ∧
    (∀ k : ℕ, k < 6 → IsRecord (16*10^k-4)) ∧
    (∀ k : ℕ, 1 ≤ k → k < 7 → IsRecord (10^k-4)) ∧
    (∀ k : ℕ, 1 ≤ k → k < 6 → IsRecord (6*10^k-12)) ∧
    (∀ k : ℕ, 5 ≤ k → k < 7 → IsRecord (10^k-2))

/-- The two transition scales before the three-digit suffix estimates apply. -/
def H2 : Prop :=
    (IsRecord 5999988 ∧ IsRecord 7999998 ∧ IsRecord 9999996 ∧
      IsRecord 9999998 ∧ IsRecord 15999996) ∧
    (IsRecord 59999988 ∧ IsRecord 79999998 ∧ IsRecord 99999996 ∧
      IsRecord 99999998 ∧ IsRecord 159999996)

/-- A single envelope for all rivals at the seven intermediate scales.
Each threshold is strict, and the threshold changes at the target itself. -/
def H3 : Prop :=
    ∀ k ∈ Icc 8 14, ∀ m : ℕ, 0 < m → m < 16*10^k-4 →
      A m < (if m < 6*10^k-12 then 582 else if m < 8*10^k-2 then 747 else
        if m < 10*10^k-4 then 846 else if m < 10*10^k-2 then 972 else 1017) * 9^(k-2)

/-- Unbounded tails, with the exponent shifted for the two powers of ten. -/
def H4 : Prop :=
    (∀ k : ℕ, 15 ≤ k → IsRecord (8 * 10 ^ k - 2)) ∧
    (∀ k : ℕ, 15 ≤ k → IsRecord (16 * 10 ^ k - 4)) ∧
    (∀ k : ℕ, 16 ≤ k → IsRecord (10 ^ k - 4)) ∧
    (∀ k : ℕ, 15 ≤ k → IsRecord (6 * 10 ^ k - 12)) ∧
    (∀ k : ℕ, 16 ≤ k → IsRecord (10 ^ k - 2))

open Short.Fixed.Frontier Short.Fixed.Frontier.Link

theorem score_checked : H3 := by
  intro k hk m hm hi
  change A m < needed k m * 9^(k-2)
  obtain ⟨lo,up⟩ := mem_Icc.mp hk
  by_cases eight : k=8
  · subst k
    exact Finite.through_eight hm hi
  by_cases small : m<cutoff k
  · exact (beginning (by omega) hm small).trans_le
      (Nat.mul_le_mul_right _ (by unfold needed; split_ifs <;> decide))
  have lower : 3*10^k≤m := by
    unfold cutoff at small
    rw [if_neg (by omega : k≠6)] at small
    have a : 10^k = 10^(k-2)*100 := by rw [show (100:ℕ)=10^2 by decide,← pow_add,Nat.sub_add_cancel (by omega : 2≤k)]
    rw [a]
    omega
  have pos : 0<10^k := by positivity
  have a := (Nat.le_div_iff_mul_le pos).mpr lower
  have b := (Nat.div_lt_iff_lt_mul pos).mpr (by omega : m<16*10^k)
  have t := Deep.all_ranges (m/10^k+1) (mem_Icc.mpr ⟨by omega,by omega⟩) k (mem_Icc.mpr ⟨by omega,up⟩)
  exact t m (by rw [Nat.add_sub_cancel]; exact Nat.div_mul_le_self _ _)
    ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)) hi

theorem checked_steps : H1 ∧ H2 ∧ H3 ∧ H4 :=
  ⟨Strips.first_scales,⟨Quarter.Next.scale_six, Quarter.Last.scale_seven⟩,score_checked,far_all⟩

#print axioms checked_steps
end RecordPacking.Certified
