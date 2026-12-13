import WindowLaw
import WindowSum
import AuditBands
namespace RecordPacking.Window
open Finset Short Strips OMA.S_oeis_a397260 Short.Fixed Short.Fixed.Frontier
open Short.Fixed.Frontier.Link

set_option maxRecDepth 9000

theorem start :
    lump 7999999 798 8 (fun p => Short.Fixed.paired p 798 8 (skip p 798 8)) ≤
    term 1 + term 2 + (1017-747)*9^14 := by
  unfold lump
  apply Finset.sup_le
  intro p hp
  have e : goal p 798 8 = 747 := by rw [goal,if_neg (by simp)]; decide
  simp only [e,Short.Fixed.paired,show ¬ (8:ℕ)=10 by decide,false_and,if_false]
  exact Nat.add_le_add_right (Nat.add_le_add (term_bound hp (q:=1) (by decide))
    (term_bound hp (q:=2) (by decide))) _

theorem series_bound (s : Finset ℕ) (h : ∀ q ∈ s, q<100000) :
    Short.Fixed.Frontier.Link.row 7999999 (fun p => Short.Fixed.allowance p 798 8 (skip p 798 8)) s ≤
      ∑ q ∈ s, term q := by
  unfold Short.Fixed.Frontier.Link.row
  apply sum_le_sum
  intro q hq
  apply Finset.sup_le
  intro p hp
  exact term_bound hp (h q hq)

theorem together {P r c N x s b : ℕ} {f : ℕ → ℕ} (eq : B c*10^(2+3)=N)
    (first : lump P r c (fun p => Short.Fixed.paired p r c (skip p r c)) ≤ x+s)
    (rest : ∀ u : Finset ℕ, (∀ q ∈ u, q<N) →
      Short.Fixed.Frontier.Link.row P (fun p => Short.Fixed.allowance p r c (skip p r c)) u ≤
        ∑ q ∈ u, f q)
    (sum : x + (∑ q ∈ Ico 3 N, f q) ≤ b) :
    Front P r c 2 ≤ b+s := by
  rw [Front,eq]
  have a := Nat.add_le_add first (rest (Ico 3 N) (fun _ h => (mem_Ico.mp h).2))
  exact a.trans ((add_right_comm _ _ _).trans_le (Nat.add_le_add_right sum _))

set_option maxHeartbeats 3000000 in
theorem front_bound :
    Front 7999999 798 8 2 ≤ 14077548508900536 + (1017-747)*9^14 :=
  together (N:=100000) (x:=term 1 + term 2) (f:=term) (by decide) start series_bound priced_sum

theorem paid : Payment 7999999 798 8 := by
  refine Or.inl ⟨2,by decide,?_⟩
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 100 front_bound)
    (cap100 8 * 5^(2+3) * 9^(13-2))).trans_lt (by decide)

end RecordPacking.Window

namespace RecordPacking.Short.Fixed.Frontier.Link
open Finset OMA.S_oeis_a397260

def FortyEight : Prop := ∀ x ∈ exceptional, x ≠ (7999999,798) → Payment x.1 x.2 (x.1/10^6+1)

theorem restore_price (h : FortyEight) : FortyNine := by
  intro x hx
  by_cases e : x=(7999999,798)
  · subst x
    exact RecordPacking.Window.paid
  exact h x hx e

#print axioms RecordPacking.Window.paid
#print axioms restore_price
end RecordPacking.Short.Fixed.Frontier.Link
