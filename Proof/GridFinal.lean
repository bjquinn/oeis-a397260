import DoubleMark
import DoubleLink
import GridShrink

namespace RecordPacking.Short.Fixed.Frontier
open Finset OMA.S_oeis_a397260

def Confirmed (c P r : ℕ) : Prop :=
  Chosen c P r ∨
  (c ∈ Icc 11 16 ∧ P/10^5 ∈ Ico ((c-1)*10) (c*10) ∧
   Strips.coeff (DoubleGrid.red (P/10^5)) (r%100) = 0)

theorem confirmed_ok {c P r : ℕ} (h : Confirmed c P r) : Cheap P r c (standard c) := by
  rcases h with checked|⟨hc,hp,flag⟩
  · exact chosen_ok checked
  have w := DoubleGrid.read_flag (by omega : r%100<100) flag (DoubleGrid.all_low hc _ hp)
  have q := DoubleGrid.low_quotas c hc
  obtain ⟨a,b⟩ := mem_Icc.mp hc
  obtain ⟨u,v⟩ := mem_Ico.mp hp
  have t : standard c = 1017 := by
    unfold standard
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  rw [t]
  exact DoubleGrid.buy_low (mem_Ico.mpr ⟨by omega,by omega⟩) (by omega) (by omega) rfl q w

def LocalPrice (c s p m : ℕ) : Prop :=
  ∀ r < 1000, m.testBit r = true →
    (s=0 ∧ (p,r) ∈ exceptional) ∨
    (∀ P : ℕ, P/10^s=p → ¬Confirmed c P r → Cheap P r c (standard c))

def Tree.Incomplete : Tree → ℕ → ℕ → ℕ → Prop
  | .tip m, c, s, p => LocalPrice c s p m
  | .branch m ta tb tc td te tf tg th ti tj, c, s, p =>
    LocalPrice c s p m ∧ 0 < s ∧
    ta.Incomplete c (s-1) (10*p+0) ∧
    tb.Incomplete c (s-1) (10*p+1) ∧
    tc.Incomplete c (s-1) (10*p+2) ∧
    td.Incomplete c (s-1) (10*p+3) ∧
    te.Incomplete c (s-1) (10*p+4) ∧
    tf.Incomplete c (s-1) (10*p+5) ∧
    tg.Incomplete c (s-1) (10*p+6) ∧
    th.Incomplete c (s-1) (10*p+7) ∧
    ti.Incomplete c (s-1) (10*p+8) ∧
    tj.Incomplete c (s-1) (10*p+9)


theorem close_row {c s p m : ℕ} (h : LocalPrice c s p m) : Row c s p m := by
  intro r hr flag
  rcases h r hr flag with edge|prices
  · exact Or.inl edge
  right
  intro P eq
  by_cases paid : Confirmed c P r
  · exact confirmed_ok paid
  exact prices P eq paid

theorem close_tree {t : Tree} {c s p : ℕ} (h : t.Incomplete c s p) : t.Valid c s p := by
  induction t generalizing s p with
  | tip m => exact close_row h
  | branch m ta tb tc td te tf tg th ti tj iha ihb ihc ihd ihe ihf ihg ihh ihi ihj =>
    rw [Tree.Incomplete] at h
    rw [Tree.Valid]
    obtain ⟨row,hs,va,vb,vc,vd,ve,vf,vg,vh,vi,vj⟩ := h
    exact ⟨close_row row,hs,iha va,ihb vb,ihc vc,ihd vd,ihe ve,ihf vf,ihg vg,ihh vh,ihi vi,ihj vj⟩

def OpenRows : Prop := ∀ c ∈ Icc 4 16, (Trace.root c).Incomplete c 6 (c-1)

def Verified (k m T : ℕ) :=
  Settled k m T ∨
  (∃ l c p : ℕ, k=l+6 ∧ c ∈ Icc 11 16 ∧ p ∈ Ico ((c-1)*10) (c*10) ∧
    Strips.coeff (DoubleGrid.red p) (m%100) = 0 ∧ 1017 ≤ T ∧
    p*10^(l+5) ≤ m ∧ m < (p+1)*10^(l+5))

theorem verified_ok {k m T : ℕ} (h : Verified k m T) : A m < T*9^(k-2) := by
  rcases h with previous|⟨l,c,p,rfl,hc,hp,flag,ht,lo,hu⟩
  · exact settled_ok previous
  · have q := DoubleGrid.low_quotas c hc
    have w := DoubleGrid.read_flag (by omega : m%100<100) flag (DoubleGrid.all_low hc p hp)
    obtain ⟨a,b⟩ := mem_Icc.mp hc
    obtain ⟨d,e⟩ := mem_Ico.mp hp
    have pos : 2 ≤ p := by omega
    have hm := lt_of_lt_of_le (by positivity : 0 < p*10^(l+5)) lo
    have cap : m < c*10^(1+l+5) := by
      rw [show 1+l+5=1+(l+5) by omega,pow_add 10 1,← mul_assoc]
      exact hu.trans_le (Nat.mul_le_mul_right _ (by omega))
    have h := DoubleGrid.worth_pass (mem_Ico.mpr ⟨by omega,by omega⟩) hm cap pos lo hu q w
    rw [show 1+l+3=l+6-2 by omega] at h
    exact h.trans_le (Nat.mul_le_mul_right _ ht)

def Unresolved (a b T z : ℕ) : Prop :=
  ∀ k : ℕ, 6 ≤ k → k < 15 → ∀ m : ℕ, floorAt z k*10^k ≤ m →
    m < a*10^k-b → ¬ Verified k m T → A m < T*9^(k-2)

def OpenScores := Unresolved 8 2 747 4 ∧ Unresolved 16 4 1017 5 ∧ Unresolved 10 4 846 5 ∧
  Unresolved 6 12 582 3 ∧ Unresolved 10 2 972 5

theorem regain {a b T z : ℕ} (h : Unresolved a b T z) : FiniteBand a b T z := by
  intro k hk sm m hlo hhi
  by_cases paid : Verified k m T
  · exact verified_ok paid
  exact h k hk sm m hlo hhi paid

theorem grid_reduction (h : OpenScores) (u : OpenRows) (d : Deep) (e : Edges) : Target := by
  obtain ⟨a,b,c,f,g⟩ := h
  exact Trace.from_trace ⟨regain a,regain b,regain c,regain f,regain g⟩
    (fun i hi => close_tree (u i hi)) d e

#print axioms confirmed_ok
#print axioms verified_ok
#print axioms grid_reduction
end RecordPacking.Short.Fixed.Frontier
