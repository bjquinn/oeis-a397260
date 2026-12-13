import Switch
import Tree6x4
import Tree7x0
import Tree8x8

namespace RecordPacking.Deep
open Finset OMA.S_oeis_a397260 Short Short.Fixed.Frontier Short.Fixed.Frontier.Link
set_option maxHeartbeats 3200000

theorem to_eight {k m : ℕ} (hk : k ∈ Icc 9 14) (hm : 0<m) (last : m<8*10^k-2) :
    A m < needed k m * 9^(k-2) := by
  by_cases early : m<cutoff k
  · exact (beginning ((by decide : 6≤9).trans (mem_Icc.mp hk).1) hm early).trans_le
      (Nat.mul_le_mul_right _ (by unfold needed; split_ifs <;> decide))
  have h : 9≤k := (mem_Icc.mp hk).1
  have lower : 3*10^k ≤ m := by
    unfold cutoff at early
    rw [if_neg (by omega : k≠6)] at early
    have a : 10^k = 10^(k-2)*100 := by rw [show (100:ℕ)=10^2 by decide,← pow_add,Nat.sub_add_cancel (by omega : 2≤k)]
    rw [a]
    omega
  have series (c : ℕ) (t : c ∈ Icc 4 8) : Range c := by
    obtain ⟨u,v⟩ := mem_Icc.mp t
    have q : c=4 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8 := by omega
    rcases q with rfl|rfl|rfl|rfl|rfl
    · exact range4
    · exact range5
    · exact range6
    · exact range7
    · exact range8
  have pos : 0<10^k := by positivity
  have a := (Nat.le_div_iff_mul_le pos).mpr lower
  have b := (Nat.div_lt_iff_lt_mul pos).mpr (by omega : m<8*10^k)
  have t := series (m/10^k+1) (mem_Icc.mpr ⟨by omega,by omega⟩) k hk
  exact t m (by rw [Nat.add_sub_cancel]; exact Nat.div_mul_le_self _ _)
    ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)) (by omega)

theorem middle_six {k : ℕ} (hk : k ∈ Icc 9 14) : IsRecord (6*10^k-12) := by
  obtain ⟨u,h⟩ := Nat.exists_eq_add_of_le ((by decide : 2≤9).trans (mem_Icc.mp hk).1)
  rw [add_comm] at h
  have lower := lower_six u
  rw [← h] at lower
  have a := Nat.pow_le_pow_right (by decide : 0<10) (mem_Icc.mp hk).1
  refine ⟨by omega,?_⟩
  intro m hm hi
  have t := to_eight hk hm (by omega)
  rw [needed,if_pos hi,show k-2=u by omega] at t
  exact t.trans_le lower

theorem middle_eight {k : ℕ} (hk : k ∈ Icc 9 14) : IsRecord (8*10^k-2) := by
  obtain ⟨u,h⟩ := Nat.exists_eq_add_of_le ((by decide : 2≤9).trans (mem_Icc.mp hk).1)
  rw [add_comm] at h
  have lower := lower_eight (u+1)
  rw [show u+1+1=k by omega,pow_succ 9 u] at lower
  have a := Nat.pow_le_pow_right (by decide : 0<10) (mem_Icc.mp hk).1
  refine ⟨by omega,?_⟩
  intro m hm hi
  have t := to_eight hk hm hi
  have price : needed k m ≤ 747 := by unfold needed; split_ifs <;> omega
  have v := t.trans_le (Nat.mul_le_mul_right _ price)
  rw [show k-2=u by omega] at v
  omega

theorem both_families :
    (∀ k : ℕ, IsRecord (8*10^k-2)) ∧ (∀ k : ℕ, 1≤k → IsRecord (6*10^k-12)) := by
  have a := Quarter.Next.scale_six
  have b := Quarter.Last.scale_seven
  have c := Finite.scale_eight
  constructor
  · intro k
    by_cases low : k<6
    · exact Strips.first_scales.1 k low
    by_cases high : 15≤k
    · exact far_all.1 k high
    have t : k=6 ∨ k=7 ∨ k=8 ∨ k ∈ Icc 9 14 := by rw [mem_Icc]; omega
    rcases t with rfl|rfl|rfl|h
    · exact a.2.1
    · exact b.2.1
    · exact c.2.1
    exact middle_eight h
  intro k hk
  by_cases low : k<6
  · exact Strips.first_scales.2.2.2.1 k hk low
  by_cases high : 15≤k
  · exact far_all.2.2.2.1 k high
  have t : k=6 ∨ k=7 ∨ k=8 ∨ k ∈ Icc 9 14 := by rw [mem_Icc]; omega
  rcases t with rfl|rfl|rfl|h
  · exact a.1
  · exact b.1
  · exact c.1
  exact middle_six h

#print axioms both_families
end RecordPacking.Deep
