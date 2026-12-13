import GridMany
import GridLink
import FrontierTrace

namespace RecordPacking.Short.Fixed.Frontier
open Finset OMA.S_oeis_a397260

/-- Prices that have already been verified for every compatible ending. -/
def Selected (c P : ℕ) :=
  c ∈ Icc 4 10 ∧ ∃ i < 100, (Grid.mask c).testBit i = true ∧ P/10^4=(c-1)*100+i

theorem selected_ok {c P : ℕ} (h : Selected c P) (r : ℕ) : Cheap P r c (standard c) := by
  obtain ⟨hc,i,hi,hit,eq⟩ := h
  have v := Grid.all_rows hc i (mem_range.mpr hi) hit
  have z := Grid.quotas c hc
  obtain ⟨a,b⟩ := mem_Icc.mp hc
  have t : standard c = Grid.target c := by
    unfold standard Grid.target
    rw [if_pos b]
  rw [t]
  exact Grid.bought (mem_Ico.mpr ⟨by omega,by omega⟩) (by omega) (by omega) eq z v

def Owed (c s p m : ℕ) : Prop :=
  ∀ r < 1000, m.testBit r = true →
    (s=0 ∧ (p,r) ∈ exceptional) ∨
    (∀ P : ℕ, P/10^s=p → ¬Selected c P → Cheap P r c (standard c))

def Tree.Pending : Tree → ℕ → ℕ → ℕ → Prop
  | .tip m, c, s, p => Owed c s p m
  | .branch m ta tb tc td te tf tg th ti tj, c, s, p =>
    Owed c s p m ∧ 0 < s ∧
    ta.Pending c (s-1) (10*p+0) ∧
    tb.Pending c (s-1) (10*p+1) ∧
    tc.Pending c (s-1) (10*p+2) ∧
    td.Pending c (s-1) (10*p+3) ∧
    te.Pending c (s-1) (10*p+4) ∧
    tf.Pending c (s-1) (10*p+5) ∧
    tg.Pending c (s-1) (10*p+6) ∧
    th.Pending c (s-1) (10*p+7) ∧
    ti.Pending c (s-1) (10*p+8) ∧
    tj.Pending c (s-1) (10*p+9)


theorem finish_row {c s p m : ℕ} (h : Owed c s p m) : Row c s p m := by
  intro r hr flag
  rcases h r hr flag with edge|prices
  · exact Or.inl edge
  right
  intro P eq
  by_cases paid : Selected c P
  · exact selected_ok paid r
  exact prices P eq paid

theorem finish_tree {t : Tree} {c s p : ℕ} (h : t.Pending c s p) : t.Valid c s p := by
  induction t generalizing s p with
  | tip m => exact finish_row h
  | branch m ta tb tc td te tf tg th ti tj iha ihb ihc ihd ihe ihf ihg ihh ihi ihj =>
    rw [Tree.Pending] at h
    rw [Tree.Valid]
    obtain ⟨row,hs,va,vb,vc,vd,ve,vf,vg,vh,vi,vj⟩ := h
    exact ⟨finish_row row,hs,iha va,ihb vb,ihc vc,ihd vd,ihe ve,ihf vf,ihg vg,ihh vh,ihi vi,ihj vj⟩

def Unpaid : Prop := ∀ c ∈ Icc 4 16, (Trace.root c).Pending c 6 (c-1)

/-- The checked subintervals at normalized scale K. -/
def Cleared (k m T : ℕ) :=
  (∃ l p : ℕ, k=l+6 ∧ ((30 ≤ p ∧ p ≤ 33) ∨ p=40) ∧ 582 ≤ T ∧
    p*10^(l+5) ≤ m ∧ m < (p+1)*10^(l+5)) ∨
  (∃ l c i : ℕ, k=l+7 ∧ c ∈ Icc 4 10 ∧ i < 100 ∧
    (Grid.mask c).testBit i = true ∧ Grid.target c ≤ T ∧
    ((c-1)*100+i)*10^(l+5) ≤ m ∧ m < ((c-1)*100+i+1)*10^(l+5))

theorem cleared_ok {k m T : ℕ} (h : Cleared k m T) : A m < T*9^(k-2) := by
  rcases h with ⟨l,p,rfl,hp,ht,lo,hi⟩|⟨l,c,i,rfl,hc,hi,bit,ht,lo,hu⟩
  · exact (Grid.initial hp lo hi).trans_le (Nat.mul_le_mul_right _ ht)
  exact (Grid.intervals hc hi bit lo hu).trans_le (Nat.mul_le_mul_right _ ht)

def Rest (a b T z : ℕ) : Prop :=
  ∀ k : ℕ, 6 ≤ k → k < 15 → ∀ m : ℕ, floorAt z k*10^k ≤ m →
    m < a*10^k-b → ¬ Cleared k m T → A m < T*9^(k-2)

def Survivors := Rest 8 2 747 4 ∧ Rest 16 4 1017 5 ∧ Rest 10 4 846 5 ∧
  Rest 6 12 582 3 ∧ Rest 10 2 972 5

theorem restore {a b T z : ℕ} (h : Rest a b T z) : FiniteBand a b T z := by
  intro k hk sm m hlo hhi
  by_cases paid : Cleared k m T
  · exact cleared_ok paid
  exact h k hk sm m hlo hhi paid

theorem reduced (h : Survivors) (u : Unpaid) (d : Deep) (e : Edges) : Target := by
  obtain ⟨a,b,c,f,g⟩ := h
  exact Trace.from_trace ⟨restore a,restore b,restore c,restore f,restore g⟩
    (fun i hi => finish_tree (u i hi)) d e

#print axioms selected_ok
#print axioms cleared_ok
#print axioms reduced
end RecordPacking.Short.Fixed.Frontier
