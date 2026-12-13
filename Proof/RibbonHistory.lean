import RibbonVec

namespace RecordPacking.Ribbon
def history (F : ℕ → ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => F n + span * history F (n-1) t

theorem hist_last (F : ℕ → ℕ) (n t : ℕ) :
    history F n (t+1) = history F n t + F (n-t) * span^t := by
  induction t generalizing n with
  | zero => simp [history]
  | succ t ih =>
    rw [history,ih,history,pow_succ,Nat.sub_sub,add_comm 1 t]
    ring

theorem hist_lt {F : ℕ → ℕ} {n : ℕ} (t : ℕ) (h : ∀ i ≤ n, F i < span) :
    history F n t < span^t := by
  induction t generalizing n with
  | zero => simp [history]
  | succ t ih =>
    have v := ih (n:=n-1) (fun i hi => h i (by omega))
    have a := Nat.mul_le_mul_left span (Nat.succ_le_of_lt v)
    rw [Nat.mul_succ] at a
    have := h n le_rfl
    rw [history,pow_succ']
    omega

theorem span_pos : 0 < span := by decide +kernel
theorem sh (t : ℕ) : shift (t+1) = span^t := by
  unfold shift span
  rw [Nat.add_sub_cancel,pow_mul]

theorem hist_mod {F : ℕ → ℕ} {n : ℕ} (t : ℕ) (h : F n < span) :
    history F n (t+1) % span = F n := by
  rw [history,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

theorem hist_rest {F : ℕ → ℕ} {n : ℕ} (t : ℕ) (h : ∀ i ≤ n, F i < span) :
    history F n (t+1) % shift (t+1) = history F n t ∧
    history F n (t+1) / shift (t+1) = F (n-t) := by
  rw [hist_last,sh,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (hist_lt t h),
    Nat.add_mul_div_right _ _ (pow_pos span_pos t),Nat.div_eq_of_lt (hist_lt t h),zero_add]
  exact ⟨rfl,rfl⟩

def score (w : ℕ → ℕ) (t : ℕ) (n : ℕ) (h : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | i+1 => max (score w t i h)
      (score w t (i-t) ((h+1)%20) + product i * w h)
termination_by n
decreasing_by all_goals omega

theorem charge (i : ℕ) : product i ≤ 729 := by
  unfold product
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega : i%10 ≤ 9) (by omega : i/10%10 ≤ 9))
    (by omega : i/100%10 ≤ 9)

theorem score_bound {w : ℕ → ℕ} (hw : ∀ h < 20, w h ≤ 81) (t n h : ℕ) (hh : h < 20) :
    score w t n h ≤ n*59049 := by
  induction n using Nat.strong_induction_on generalizing h with
  | h n ih =>
    cases n with
    | zero => rw [score,zero_mul]
    | succ n =>
      have u := ih n (Nat.lt_succ_self n) h hh
      have v := ih (n-t) (by omega) ((h+1)%20) (by omega)
      have p := Nat.mul_le_mul (charge n) (hw h hh)
      rw [score]
      omega
end RecordPacking.Ribbon
