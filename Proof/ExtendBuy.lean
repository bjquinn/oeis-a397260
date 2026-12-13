import ExtendLaw

namespace RecordPacking.Extend
open Finset Strips Short OMA.S_oeis_a397260 Inner Short.Fixed.Frontier

theorem one {P p r k : ℕ} (lo : 4000000 ≤ P) (hi : P < 5000000)
    (hk : k ≤ 2) (hP : P/10^(k+1)=p) (h : test p (r%100) (3-k) = true) :
    Cheap P r 5 582 := by
  have a : 0<p ∧ p<10000000 := by
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> omega
  have e : P/10^(6-(5-k))=p := by rwa [show 6-(5-k)=k+1 by omega]
  rw [test,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
  rw [show 3-k=5-k-2 by omega] at h
  rcases h with v|v
  · exact Uniform.deep (a:=5-k) (t:=19251614) (by decide) a.1 a.2 e
      (by omega) (by omega) (by decide) v
  · exact deep (a:=5-k) a.1 a.2 e (by omega) (by omega) v

theorem done_visit {P p r k : ℕ} (lo : 4000000 ≤ P) (hi : P < 5000000)
    (hk : k ≤ 2) (hP : P/10^(k+1)=p) (h : visit p (r%100) k = true) :
    Cheap P r 5 582 := by
  induction k generalizing p with
  | zero =>
    rw [visit] at h
    exact one lo hi hk hP h
  | succ k ih =>
    rw [visit,Bool.or_eq_true] at h
    rcases h with v|v
    · exact one lo hi hk hP v
    let x := P/10^(k+1)
    have q : x/10=p := by unfold x; rw [Nat.div_div_eq_div_mul,← pow_succ,hP]
    have b := List.all_eq_true.mp v (x%10) (List.mem_range.mpr (by omega))
    exact ih (p:=p*10+x%10) (by omega) (by change x=p*10+x%10; omega) b

theorem checked_ok {P p : ℕ} (r : ℕ) (lo : 4000000 ≤ P) (hi : P < 5000000)
    (eq : P/10000=p) (h : Checked p) : Cheap P r 5 582 := by
  obtain ⟨z,hz,all⟩ := h
  have hr : r%100<100 := by omega
  have ok := all (r%100) (mem_range.mpr hr)
  rw [flag,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with v|v
  · exact Uniform.bought (t:=19251614) (by decide) (by omega) (by omega) eq
      (by decide) (Grid.read_flag hr v hz)
  have b := List.all_eq_true.mp v (P/1000%10) (List.mem_range.mpr (by omega))
  exact done_visit (k:=2) (p:=p*10+P/1000%10) lo hi (by decide) (by omega) b

#print axioms checked_ok
end RecordPacking.Extend
