import Record38
import Primes16x10
import FarAll
namespace RecordPacking.Finite
open Finset OMA.S_oeis_a397260 Short Short.Fixed.Frontier Short.Fixed.Frontier.Link
open Thin Pratt
set_option maxHeartbeats 2600000


theorem seg16 : Seg 8 16 := checked_eight (by decide) stripe16_15 all16

theorem through_eight {m : ℕ} (hm : 0<m) (hi : m<1599999996) : A m < needed 8 m * 9^6 := by
  by_cases a : m<1500000000
  · exact until16 hm a
  exact seg16 m (by omega) (by omega) hi

theorem record39 : IsRecord 1599999996 := by
  refine ⟨by decide,?_⟩
  intro m hm hi
  have h := through_eight hm hi
  apply lt_of_lt_of_le _ (lower_sixteen 7)
  unfold needed at h
  split_ifs at h <;> omega

theorem scale_eight : IsRecord 599999988 ∧ IsRecord 799999998 ∧ IsRecord 999999996 ∧
    IsRecord 999999998 ∧ IsRecord 1599999996 :=
  ⟨record35, record36, record37, record38, record39⟩

def NineOn : Prop :=
  ∀ k ∈ Icc 9 14, ∀ m ∈ Ico (cutoff k) (16*10^k-4),
    ¬Verified k m (needed k m) → A m < needed k m*9^(k-2)

theorem after_eight (scores : NineOn) : Target := by
  apply only_finite
  intro k hk m hm missing
  obtain ⟨lo,hi⟩ := mem_Icc.mp hk
  by_cases h : k=8
  · subst k
    have a : 359000000 ≤ m := (mem_Ico.mp hm).1
    exact through_eight (by omega) (mem_Ico.mp hm).2
  exact scores _ (mem_Icc.mpr ⟨by omega,hi⟩) _ hm missing

#print axioms scale_eight
#print axioms after_eight
end RecordPacking.Finite