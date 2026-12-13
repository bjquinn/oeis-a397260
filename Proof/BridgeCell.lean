import BridgeCost

namespace RecordPacking.Short.Fixed.Frontier.Link
open Finset OMA.S_oeis_a397260

/-- The rightmost 998 cell in band 10 uses the actual offset 2.
Every other cell starts at the least excluded offset in its band. -/
def Cell (p r c : ℕ) : Prop :=
  if c=10 ∧ p=lastP ∧ r=998 then tested p r c 1 1017
  else tested p r c (excluded c) (standard c)

def Endpoints : Prop :=
  ∀ c ∈ Icc 4 16, ∀ p ∈ Ico ((c-1)*10^12) (c*10^12), ∀ r < 1000,
    (p/10^6,r) ∈ exceptional → Cell p r c

theorem size (c : ℕ) : excluded c ≤ 12 ∧ excluded c ≠ 1 := by
  unfold excluded
  split_ifs <;> decide

theorem normal {p r c e : ℕ} (h : Cell p r c) (hu : excluded c ≤ e) :
    tested p r c e (standard c) := by
  unfold Cell at h
  split at h
  next t =>
    obtain ⟨rfl,rfl,rfl⟩ := t
    exact back hu h
  next => exact relax (size c).1 (size c).2 hu h

theorem edge {p r c e T : ℕ} (h : Cell p r c)
    (hp : p+1=c*10^12) (hr : r+e+1=10^3) (hm : (c,e,T) ∈ boundary) :
    tested p r c e T := by
  have m : c=10 ∧ e=1 ∧ T=1017 ∨ Simple c e T := menu _ hm
  rcases m with ⟨rfl,rfl,rfl⟩|⟨uncap,small,paid⟩
  · have ha : p=lastP := by unfold lastP; omega
    have hb : r=998 := by omega
    rwa [Cell,if_pos ⟨rfl,ha,hb⟩] at h
  · rw [show c*10^12-1=p by omega] at paid
    rw [show 999-e=r by omega] at uncap
    rw [Cell,if_neg (by omega)] at h
    exact across small uncap paid h

#print axioms normal
#print axioms edge
end RecordPacking.Short.Fixed.Frontier.Link
