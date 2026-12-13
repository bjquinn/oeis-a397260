import SmallRange
namespace RecordPacking.Short.Fixed.Frontier.Link
open Finset OMA.S_oeis_a397260

def cutoff (k : ℕ) := if k=6 then 3800000 else 359*10^(k-2)
def needed (k m : ℕ) :=
  if m < 6*10^k-12 then 582 else if m < 8*10^k-2 then 747 else
  if m < 10*10^k-4 then 846 else if m < 10*10^k-2 then 972 else 1017

/-- A single comparison per remaining rival, irrespective of how many
of the five assertions that rival occurs in. -/
def Challengers : Prop :=
  ∀ k ∈ Icc 6 14, ∀ m ∈ Ico (cutoff k) (16*10^k-4),
    ¬Verified k m (needed k m) → A m < needed k m * 9^(k-2)

theorem beginning {m k : ℕ} (hk : 6 ≤ k) (hm : 0 < m) (hi : m < cutoff k) :
    A m < 582*9^(k-2) := by
  unfold cutoff at hi
  split at hi
  next e =>
    subst k
    exact Grid.six hm hi
  next h =>
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 7 ≤ k by omega)
    rw [show 7+l-2=l+5 by omega] at hi ⊢
    exact Grid.seven hm hi

theorem battle (h : Challengers) {m k : ℕ} (hk : 6 ≤ k) (sm : k < 15)
    (hm : 0 < m) (hi : m < 16*10^k-4) :
    A m < needed k m * 9^(k-2) := by
  by_cases done : m < cutoff k
  · have low : 582 ≤ needed k m := by unfold needed; split_ifs <;> decide
    exact (beginning hk hm done).trans_le (Nat.mul_le_mul_right _ low)
  by_cases hit : Verified k m (needed k m)
  · exact verified_ok hit
  exact h k (mem_Icc.mpr ⟨hk,by omega⟩) m (mem_Ico.mpr ⟨le_of_not_gt done,hi⟩) hit

theorem accounts (h : Challengers) : OpenScores := by
  have at_least {m k z : ℕ} (hz : 3 ≤ z) (hm : floorAt z k*10^k ≤ m) : 0 < m := by
    have pos : 0 < floorAt z k := by unfold floorAt; split_ifs <;> omega
    exact lt_of_lt_of_le (by positivity) hm
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro k hk sm m hm hi _ <;>
    apply lt_of_lt_of_le (battle h hk sm (at_least (by decide) hm) (by omega)) <;>
    apply Nat.mul_le_mul_right <;> unfold needed <;> split_ifs <;> omega

theorem final_step (scores : Challengers) (rows : OpenRows) (price : FortyNine) : Target :=
  suffices_49 (accounts scores) rows price

#print axioms beginning
#print axioms accounts
#print axioms final_step
end RecordPacking.Short.Fixed.Frontier.Link
