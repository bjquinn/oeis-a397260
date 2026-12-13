import RibbonChoose
import RibbonHistory
namespace RecordPacking.Ribbon

theorem zeros (n : ℕ) : vec n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [vec,ih,mul_zero,add_zero]

def line (w : ℕ → ℕ) (t i : ℕ) := vec 20 (score w t i)

theorem fit {w : ℕ → ℕ} (hw : ∀ h < 20, w h ≤ 81) (t i : ℕ) (hi : i ≤ 1000)
    (h : ℕ) (hh : h < 20) : score w t i h < H :=
  (score_bound hw t i h hh).trans_lt (by unfold H; omega)

theorem line_lt {w : ℕ → ℕ} (hw : ∀ h < 20, w h ≤ 81) (t i : ℕ) (hi : i ≤ 1000) :
    line w t i < span := by
  have h := vec_lt (n:=20) (score w t i) (fun k hk => (fit hw t i hi k hk).trans (by decide))
  exact h.trans_eq (pow_mul 2 28 20).symm

theorem next_line {w : ℕ → ℕ} (hw : ∀ h < 20, w h ≤ 81)
    (t i : ℕ) (hi : i < 1000) :
    choose (line w t i) (rot (line w t (i-t)) + product i * vec 20 w) = line w t (i+1) := by
  have s : ∀ h < 20, score w t (i-t) ((h+1)%20) + product i * w h < H := by
    intro h hh
    have k := fit hw t (i+1) hi h hh
    rw [score] at k
    exact (le_max_right _ _).trans_lt k
  have v := (fit hw t (i-t) (by omega) 0 (by decide)).trans (by decide : H < base)
  unfold line
  rw [rotate _ v,vec_mul,vec_add,choose_eq _ _ (fit hw t i hi.le) s]
  apply vec_congr
  intro j _
  symm
  rw [score]

theorem run_correct {w : ℕ → ℕ} (hw : ∀ h < 20, w h ≤ 81) (t n : ℕ) (hn : n ≤ 1000) :
    run (vec 20 w) (t+1) n = history (line w t) n (t+1) := by
  have z : line w t 0 = 0 := by
    refine Eq.trans (vec_congr ?_) (zeros 20)
    intro i _
    rw [score]
  induction n with
  | zero =>
    rw [run]
    suffices ∀ k, history (line w t) 0 k = 0 from (this _).symm
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [history,z,Nat.zero_sub,ih,mul_zero,add_zero]
  | succ n ih =>
    have h : ∀ i ≤ n, line w t i < span := fun i h => line_lt hw t i (by omega)
    obtain ⟨rest,back⟩ := hist_rest t h
    rw [run,ih (by omega)]
    unfold next
    dsimp only
    rw [hist_mod t (h n le_rfl),rest,back,next_line hw t n hn,history.eq_2 (line w t) (n+1) t]
    rw [Nat.add_sub_cancel,add_comm,mul_comm]

theorem all_zero {n : ℕ} {f : ℕ → ℕ} (h : vec n f = 0) (i : ℕ) (hi : i < n) : f i = 0 := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [vec] at h
    have a : f 0 = 0 := by omega
    have b : vec n (fun i => f (i+1)) = 0 := by unfold base at h; omega
    cases i with
    | zero => exact a
    | succ i => exact ih b i (by omega)

theorem test_ok {r g m : ℕ} {w : ℕ → ℕ} (hw : ∀ h < 20, w h ≤ 81)
    (e : weight r = vec 20 w) (hg : 0 < g) (tested : test r g m = true)
    (h : ℕ) (hh : h < 20) : score w (g-1) 1000 h ≤ m := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
  change score w t 1000 h ≤ m
  have ok : test r (t+1) m = true := tested
  rw [test,beq_iff_eq,result,e,run_correct hw t 1000 le_rfl,
      hist_mod t (line_lt hw t 1000 le_rfl),line,constant,vec_add] at ok
  have small : ∀ a < 20, score w t 1000 a + (2^27 - 1 - m) < base := by
    intro a ha
    have := fit hw t 1000 le_rfl a ha
    unfold H base at *
    omega
  unfold flag at ok
  rw [constant,vec_and _ _ small (fun _ _ => by decide : ∀ _i < 20, 2^27 < base)] at ok
  have p := all_zero ok h hh
  change (score w t 1000 h + (2^27-1-m)) &&& H = 0 at p
  rw [bit_value (small h hh)] at p
  unfold H at p
  split at p <;> omega
#print axioms test_ok
end RecordPacking.Ribbon
