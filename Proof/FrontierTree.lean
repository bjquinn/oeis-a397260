import FrontierHigh
namespace RecordPacking.Short.Fixed.Frontier
open Finset

inductive Tree where
  | tip (m : ℕ)
  | branch (m : ℕ) (ta tb tc td te tf tg th ti tj : Tree)

/-- A bit asserts that a prefix covers this ending, or that all of
its children cover this ending. -/
def Tree.mask : Tree → ℕ
  | .tip m => m
  | .branch m ta tb tc td te tf tg th ti tj =>
    m ||| (ta.mask &&& tb.mask &&& tc.mask &&& td.mask &&& te.mask &&& tf.mask &&& tg.mask &&& th.mask &&& ti.mask &&& tj.mask)

def Row (c s p m : ℕ) : Prop :=
  ∀ r < 1000, m.testBit r = true →
    (s=0 ∧ (p,r) ∈ exceptional) ∨
    (∀ P : ℕ, P/10^s=p → Cheap P r c (standard c))

def Tree.Valid : Tree → ℕ → ℕ → ℕ → Prop
  | .tip m, c, s, p => Row c s p m
  | .branch m ta tb tc td te tf tg th ti tj, c, s, p =>
    Row c s p m ∧ 0 < s ∧
    ta.Valid c (s-1) (10*p+0) ∧
    tb.Valid c (s-1) (10*p+1) ∧
    tc.Valid c (s-1) (10*p+2) ∧
    td.Valid c (s-1) (10*p+3) ∧
    te.Valid c (s-1) (10*p+4) ∧
    tf.Valid c (s-1) (10*p+5) ∧
    tg.Valid c (s-1) (10*p+6) ∧
    th.Valid c (s-1) (10*p+7) ∧
    ti.Valid c (s-1) (10*p+8) ∧
    tj.Valid c (s-1) (10*p+9)

theorem local_result {m c s p P r : ℕ} (row : Row c s p m)
    (hr : r < 1000) (bit : m.testBit r = true) (pos : P/10^s=p)
    (out : (P,r) ∉ exceptional) : Cheap P r c (standard c) := by
  rcases row r hr bit with ⟨rfl,ex⟩|h
  · simp only [pow_zero,Nat.div_one] at pos
    exact False.elim (out (pos.symm ▸ ex))
  exact h P pos

theorem follows {t : Tree} {m c s P r : ℕ} (ht : t.Valid c s m) (hr : r < 1000)
    (pos : P/10^s=m) (out : (P,r) ∉ exceptional)
    (bit : t.mask.testBit r = true) : Cheap P r c (standard c) := by
  induction t generalizing s m with
  | tip u => exact local_result ht hr bit pos out
  | branch u ta tb tc td te tf tg th ti tj iha ihb ihc ihd ihe ihf ihg ihh ihi ihj =>
    rw [Tree.mask,Nat.testBit_or,Bool.or_eq_true] at bit
    rw [Tree.Valid] at ht
    obtain ⟨row,hs,va,vb,vc,vd,ve,vf,vg,vh,vi,vj⟩ := ht
    rcases bit with here|all
    · exact local_result row hr here pos out
    simp only [Nat.testBit_and, Bool.and_eq_true] at all
    have step : P/10^(s-1)/10=m := by
      rw [Nat.div_div_eq_div_mul,← pow_succ,Nat.sub_add_cancel hs,pos]
    have split : P/10^(s-1)=10*m+0 ∨
        P/10^(s-1)=10*m+1 ∨
        P/10^(s-1)=10*m+2 ∨
        P/10^(s-1)=10*m+3 ∨
        P/10^(s-1)=10*m+4 ∨
        P/10^(s-1)=10*m+5 ∨
        P/10^(s-1)=10*m+6 ∨
        P/10^(s-1)=10*m+7 ∨
        P/10^(s-1)=10*m+8 ∨
        P/10^(s-1)=10*m+9 := by omega
    rcases split with ha|hb|hc|hd|he|hf|hg|hh|hi|hj
    · exact iha va ha all.1.1.1.1.1.1.1.1.1
    · exact ihb vb hb all.1.1.1.1.1.1.1.1.2
    · exact ihc vc hc all.1.1.1.1.1.1.1.2
    · exact ihd vd hd all.1.1.1.1.1.1.2
    · exact ihe ve he all.1.1.1.1.1.2
    · exact ihf vf hf all.1.1.1.1.2
    · exact ihg vg hg all.1.1.1.2
    · exact ihh vh hh all.1.1.2
    · exact ihi vi hi all.1.2
    · exact ihj vj hj all.2

set_option maxRecDepth 5000 in
theorem full : ∀ r ∈ range 1000, ((2:ℕ)^1000-1).testBit r = true := by
  decide +kernel

#print axioms follows
#print axioms full
end RecordPacking.Short.Fixed.Frontier
