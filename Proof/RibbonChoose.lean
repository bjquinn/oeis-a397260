import RibbonVec

namespace RecordPacking.Ribbon

def H : ℕ := 2^27

theorem constant (k : ℕ) : k * ones = vec 20 (fun _ => k) := by
  have e : ones = vec 20 (fun _ => 1) := by decide +kernel
  rw [e,vec_mul]
  simp

theorem bit_value {z : ℕ} (h : z < base) :
    z &&& H = if H ≤ z then H else 0 := by
  let v := z &&& H
  have em : v%H=0 := by
    unfold v H
    rw [Nat.and_mod_two_pow,Nat.mod_self,Nat.and_zero]
  have ed : v/H=z/H := by
    unfold v H
    rw [Nat.and_div_two_pow,Nat.div_self (by decide : 0 < (2:ℕ)^27),Nat.and_one_is_mod]
    exact Nat.mod_eq_of_lt (by unfold base at h; omega)
  have e := Nat.mod_add_div v H
  rw [em,zero_add,ed] at e
  change v = _
  rw [← e]
  unfold H base at *
  split <;> omega

def pick (f g : ℕ → ℕ) (i : ℕ) : ℕ := if f i ≤ g i then 1 else 0

theorem flags (f g : ℕ → ℕ) (hf : ∀ i < 20, f i < H) (hg : ∀ i < 20, g i < H) :
    (flag + vec 20 g - vec 20 f) &&& flag = H * vec 20 (pick f g) := by
  unfold flag
  rw [← show H=(2:ℕ)^27 from rfl,constant,vec_add,vec_sub _ _ (fun i hi => (hf i hi).le.trans
    (Nat.le_add_right _ _))]
  have small : ∀ i < 20, H + g i - f i < base := by
    intro i hi
    have := hg i hi
    unfold H base at *
    omega
  rw [vec_and _ _ small (fun _ _ => by decide : ∀ i < 20, H < base),vec_mul]
  apply vec_congr
  intro i hi
  rw [bit_value (small i hi)]
  unfold pick
  have a := hf i hi
  unfold H at *
  split <;> split <;> omega

theorem masks (f g : ℕ → ℕ) (hf : ∀ i < 20, f i < H) (hg : ∀ i < 20, g i < H) :
    let z := (flag + vec 20 g - vec 20 f) &&& flag
    z - z / 2^27 = vec 20 (fun i => (H-1)*pick f g i) := by
  dsimp only
  rw [flags f g hf hg, show (2:ℕ)^27=H from rfl,
    Nat.mul_div_cancel_left _ (by decide : 0 < H),← vec_mul, Nat.sub_mul, one_mul]

theorem choose_eq (f g : ℕ → ℕ) (hf : ∀ i < 20, f i < H) (hg : ∀ i < 20, g i < H) :
    choose (vec 20 f) (vec 20 g) = vec 20 (fun i => max (f i) (g i)) := by
  have hf' : ∀ i < 20, f i < base := fun i hi => (hf i hi).trans (by decide)
  have hg' : ∀ i < 20, g i < base := fun i hi => (hg i hi).trans (by decide)
  have sm : ∀ i < 20, f i ^^^ g i < base := fun i hi =>
    Nat.xor_lt_two_pow (hf' i hi) (hg' i hi)
  have ms : ∀ i < 20, (H-1)*pick f g i < base := by
    intro i _
    unfold pick
    split <;> decide
  unfold choose
  dsimp only
  rw [masks f g hf hg,vec_xor f g hf' hg',vec_and _ _ sm ms,
    vec_xor _ _ hf' (fun i hi => Nat.and_lt_two_pow _ (ms i hi))]
  apply vec_congr
  intro i hi
  unfold pick
  split
  next h =>
    rw [mul_one, H, Nat.and_two_pow_sub_one_of_lt_two_pow
      (Nat.xor_lt_two_pow (hf i hi) (hg i hi)),← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,
      max_eq_right h]
  next h => rw [mul_zero,Nat.and_zero,Nat.xor_zero,max_eq_left (le_of_not_ge h)]

#print axioms choose_eq
end RecordPacking.Ribbon
