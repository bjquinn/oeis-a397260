import GridMarked
import GridPending

namespace RecordPacking.Short.Fixed.Frontier
open Finset OMA.S_oeis_a397260

def Chosen (c P r : ℕ) : Prop :=
  Selected c P ∨
  (c ∈ Icc 4 10 ∧ P/10^5 ∈ Ico ((c-1)*10) (c*10) ∧
   Strips.coeff (Grid.red (P/10^5)) (r%100) = 0)

theorem chosen_ok {c P r : ℕ} (h : Chosen c P r) : Cheap P r c (standard c) := by
  rcases h with checked|⟨hc,hp,flag⟩
  · exact selected_ok checked r
  have w := Grid.read_flag (by omega : r%100<100) flag (Grid.all_low hc _ hp)
  have q := Grid.low_quotas c hc
  obtain ⟨a,b⟩ := mem_Icc.mp hc
  obtain ⟨u,v⟩ := mem_Ico.mp hp
  have t : standard c = Grid.target c := by
    unfold standard Grid.target
    rw [if_pos b]
  rw [t]
  exact Grid.buy_low (mem_Ico.mpr ⟨by omega,by omega⟩) (by omega) (by omega) rfl q w

def OwedMarked (c s p m : ℕ) : Prop :=
  ∀ r < 1000, m.testBit r = true →
    (s=0 ∧ (p,r) ∈ exceptional) ∨
    (∀ P : ℕ, P/10^s=p → ¬Chosen c P r → Cheap P r c (standard c))

def Tree.PendingMarked : Tree → ℕ → ℕ → ℕ → Prop
  | .tip m, c, s, p => OwedMarked c s p m
  | .branch m ta tb tc td te tf tg th ti tj, c, s, p =>
    OwedMarked c s p m ∧ 0 < s ∧
    ta.PendingMarked c (s-1) (10*p+0) ∧
    tb.PendingMarked c (s-1) (10*p+1) ∧
    tc.PendingMarked c (s-1) (10*p+2) ∧
    td.PendingMarked c (s-1) (10*p+3) ∧
    te.PendingMarked c (s-1) (10*p+4) ∧
    tf.PendingMarked c (s-1) (10*p+5) ∧
    tg.PendingMarked c (s-1) (10*p+6) ∧
    th.PendingMarked c (s-1) (10*p+7) ∧
    ti.PendingMarked c (s-1) (10*p+8) ∧
    tj.PendingMarked c (s-1) (10*p+9)


theorem mark_row {c s p m : ℕ} (h : OwedMarked c s p m) : Row c s p m := by
  intro r hr flag
  rcases h r hr flag with edge|prices
  · exact Or.inl edge
  right
  intro P eq
  by_cases paid : Chosen c P r
  · exact chosen_ok paid
  exact prices P eq paid

theorem mark_tree {t : Tree} {c s p : ℕ} (h : t.PendingMarked c s p) : t.Valid c s p := by
  induction t generalizing s p with
  | tip m => exact mark_row h
  | branch m ta tb tc td te tf tg th ti tj iha ihb ihc ihd ihe ihf ihg ihh ihi ihj =>
    rw [Tree.PendingMarked] at h
    rw [Tree.Valid]
    obtain ⟨row,hs,va,vb,vc,vd,ve,vf,vg,vh,vi,vj⟩ := h
    exact ⟨mark_row row,hs,iha va,ihb vb,ihc vc,ihd vd,ihe ve,ihf vf,ihg vg,ihh vh,ihi vi,ihj vj⟩

def MissingRows : Prop := ∀ c ∈ Icc 4 16, (Trace.root c).PendingMarked c 6 (c-1)

/-- The checked subintervals at normalized scale K. -/
def Settled (k m T : ℕ) :=
  (∃ l c p : ℕ, k=l+6 ∧ c ∈ Icc 4 10 ∧ p ∈ Ico ((c-1)*10) (c*10) ∧
    Strips.coeff (Grid.red p) (m%100) = 0 ∧ Grid.target c ≤ T ∧
    p*10^(l+5) ≤ m ∧ m < (p+1)*10^(l+5)) ∨
  (∃ l p : ℕ, k=l+6 ∧ ((30 ≤ p ∧ p ≤ 33) ∨ p=40) ∧ 582 ≤ T ∧
    p*10^(l+5) ≤ m ∧ m < (p+1)*10^(l+5)) ∨
  (∃ l c i : ℕ, k=l+7 ∧ c ∈ Icc 4 10 ∧ i < 100 ∧
    (Grid.mask c).testBit i = true ∧ Grid.target c ≤ T ∧
    ((c-1)*100+i)*10^(l+5) ≤ m ∧ m < ((c-1)*100+i+1)*10^(l+5))

theorem settled_ok {k m T : ℕ} (h : Settled k m T) : A m < T*9^(k-2) := by
  rcases h with ⟨l,c,p,rfl,hc,hp,flag,ht,lo,hu⟩|⟨l,p,rfl,hp,ht,lo,hi⟩|⟨l,c,i,rfl,hc,hi,bit,ht,lo,hu⟩
  · have q := Grid.low_quotas c hc
    have w := Grid.read_flag (by omega : m%100<100) flag (Grid.all_low hc p hp)
    obtain ⟨a,b⟩ := mem_Icc.mp hc
    obtain ⟨d,e⟩ := mem_Ico.mp hp
    have pos : 0 < p := by omega
    have hm := lt_of_lt_of_le (by positivity : 0 < p*10^(l+5)) lo
    have cap : m < c*10^(1+l+5) := by
      rw [show 1+l+5=1+(l+5) by omega,pow_add 10 1,← mul_assoc]
      exact hu.trans_le (Nat.mul_le_mul_right _ (by omega))
    have h := Grid.worth_pass (mem_Ico.mpr ⟨by omega,by omega⟩) hm cap pos lo hu q w
    rw [show 1+l+3=l+6-2 by omega] at h
    exact h.trans_le (Nat.mul_le_mul_right _ ht)
  · exact (Grid.initial hp lo hi).trans_le (Nat.mul_le_mul_right _ ht)
  exact (Grid.intervals hc hi bit lo hu).trans_le (Nat.mul_le_mul_right _ ht)

def Rival (a b T z : ℕ) : Prop :=
  ∀ k : ℕ, 6 ≤ k → k < 15 → ∀ m : ℕ, floorAt z k*10^k ≤ m →
    m < a*10^k-b → ¬ Settled k m T → A m < T*9^(k-2)

def MissingScores := Rival 8 2 747 4 ∧ Rival 16 4 1017 5 ∧ Rival 10 4 846 5 ∧
  Rival 6 12 582 3 ∧ Rival 10 2 972 5

theorem recover {a b T z : ℕ} (h : Rival a b T z) : FiniteBand a b T z := by
  intro k hk sm m hlo hhi
  by_cases paid : Settled k m T
  · exact settled_ok paid
  exact h k hk sm m hlo hhi paid

theorem marked_reduction (h : MissingScores) (u : MissingRows) (d : Deep) (e : Edges) : Target := by
  obtain ⟨a,b,c,f,g⟩ := h
  exact Trace.from_trace ⟨recover a,recover b,recover c,recover f,recover g⟩
    (fun i hi => mark_tree (u i hi)) d e

#print axioms chosen_ok
#print axioms settled_ok
#print axioms marked_reduction
end RecordPacking.Short.Fixed.Frontier
