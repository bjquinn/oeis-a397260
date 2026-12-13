import BridgeFinal

namespace RecordPacking.Short.Fixed.Frontier.Link
open Finset OMA.S_oeis_a397260

def window (P : ℕ) := Ico (P*10^6) ((P+1)*10^6)

def skip (p r c : ℕ) :=
  if c=10 ∧ p=lastP ∧ r=998 then 1 else excluded c
def goal (p r c : ℕ) :=
  if c=10 ∧ p=lastP ∧ r=998 then 1017 else standard c

def lump (P r c : ℕ) (a : ℕ → ℕ) :=
  (window P).sup fun p => a p + (1017 - goal p r c)*9^14

def row (P : ℕ) (f : ℕ → ℕ → ℕ) (s : Finset ℕ) :=
  ∑ q ∈ s, (window P).sup (fun p => f p q)

def Front (P r c j : ℕ) :=
  lump P r c (fun p => paired p r c (skip p r c)) +
  row P (fun p => allowance p r c (skip p r c)) (Ico 3 (B c*10^(j+3)))

def Plus (P r : ℕ) :=
  lump P r 10 (fun p => triple p r (skip p r 10)) +
  row P (fun p => other p r (skip p r 10)) ((Ico 3 (10^7)).erase 14)

def Payment (P r c : ℕ) : Prop :=
  (∃ j ≤ 4, 100 * Front P r c j + cap100 c * 5^(j+3) * 9^(13-j) < 100 * (1017*9^14)) ∨
  (c=10 ∧ (r%100=78 ∨ r%100=98 ∨ r%100=88) ∧
     1000 * Plus P r + Paired.price1000 r * 9^16 < 1000 * (1017*9^14))

def FortyNine : Prop := ∀ x ∈ exceptional, Payment x.1 x.2 (x.1/10^6+1)

theorem charge_one {p P : ℕ} (hp : p ∈ window P) (r c : ℕ) (a : ℕ → ℕ)
    (f : ℕ → ℕ → ℕ) (s : Finset ℕ) :
    a p + (∑ q ∈ s, f p q) + (1017-goal p r c)*9^14 ≤ lump P r c a + row P f s := by
  rw [add_right_comm]
  exact Nat.add_le_add (le_sup (f:=fun z => a z+(1017-goal z r c)*9^14) hp)
    (sum_le_sum (fun q _ => le_sup (f:=fun z => f z q) hp))

theorem spend {p P r c : ℕ} (hp : p ∈ window P) (h : Payment P r c) :
    Cell p r c := by
  suffices checked : tested p r c (skip p r c) (goal p r c) by
    unfold skip goal at checked
    unfold Cell
    split_ifs at checked ⊢ <;> assumption
  rcases h with ⟨j,hj,paid⟩|⟨rfl,ok,paid⟩
  · refine Or.inl ⟨j,hj,?_⟩
    have a := charge_one hp r c (fun t => paired t r c (skip t r c))
      (fun t => allowance t r c (skip t r c)) (Ico 3 (B c*10^(j+3)))
    unfold Front at paid
    omega
  · refine Or.inr ⟨rfl,ok,?_⟩
    have a := charge_one hp r 10 (fun t => triple t r (skip t r 10))
      (fun t => other t r (skip t r 10)) ((Ico 3 (10^7)).erase 14)
    unfold Plus at paid
    omega

theorem all_cells (h : FortyNine) : Endpoints := by
  intro c hc p hp r _ hr
  have hi := mem_Ico.mp hp
  have q : p/10^6/10^6+1=c := by omega
  have price : Payment (p/10^6) r (p/10^6/10^6+1) := h (p/10^6,r) hr
  rw [q] at price
  exact spend (P:=p/10^6) (p:=p) (mem_Ico.mpr ⟨by omega,by omega⟩) price

theorem suffices_49 (scores : OpenScores) (rows : OpenRows) (pay : FortyNine) : Target :=
  three_suffice scores rows (all_cells pay)

#print axioms spend
#print axioms all_cells
#print axioms suffices_49
end RecordPacking.Short.Fixed.Frontier.Link
