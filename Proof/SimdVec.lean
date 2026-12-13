import SimdBase

namespace RecordPacking.Simd

def vec : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + base * vec n (fun i => f (i+1))

theorem vec_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i = g i) :
    vec n f = vec n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [vec,vec,h 0 (by omega),ih (f:=fun i => f (i+1)) (g:=fun i => g (i+1))
      (fun i hi => h _ (by omega))]

theorem vec_add (n : ℕ) (f g : ℕ → ℕ) :
    vec n f + vec n g = vec n (fun i => f i + g i) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [vec,vec,vec,← ih]; ring

theorem vec_mul (k n : ℕ) (f : ℕ → ℕ) :
    k * vec n f = vec n (fun i => k*f i) := by
  induction n generalizing f with
  | zero => simp [vec]
  | succ n ih => rw [vec,vec,← ih]; ring

theorem vec_sub {n : ℕ} (f g : ℕ → ℕ) (h : ∀ i < n, g i ≤ f i) :
    vec n f - vec n g = vec n (fun i => f i - g i) := by
  have e : vec n (fun i => f i - g i) + vec n g = vec n f := by
    rw [vec_add]
    exact vec_congr fun i hi => Nat.sub_add_cancel (h i hi)
  rw [← e,Nat.add_sub_cancel]

theorem vec_lt {n : ℕ} (f : ℕ → ℕ) (h : ∀ i < n, f i < base) :
    vec n f < base^n := by
  induction n generalizing f with
  | zero => simp [vec]
  | succ n ih =>
    have v := ih (fun i => f (i+1)) (fun i hi => h _ (by omega))
    have u := Nat.mul_le_mul_left base (Nat.succ_le_of_lt v)
    rw [Nat.mul_succ] at u
    have := h 0 (by omega)
    rw [vec,pow_succ']
    omega

theorem vec_end (n : ℕ) (f : ℕ → ℕ) :
    vec (n+1) f = vec n f + base^n * f n := by
  induction n generalizing f with
  | zero => simp [vec]
  | succ n ih =>
    rw [vec,ih,vec,pow_succ]
    ring

theorem vec_mod (n : ℕ) (f : ℕ → ℕ) (h : f 0 < base) :
    vec (n+1) f % base = f 0 := by
  rw [vec,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

theorem vec_div (n : ℕ) (f : ℕ → ℕ) (h : f 0 < base) :
    vec (n+1) f / base = vec n (fun i => f (i+1)) := by
  rw [vec,Nat.add_mul_div_left _ _ (by decide : 0 < base),Nat.div_eq_of_lt h,zero_add]

theorem eq_base {x y : ℕ} (hm : x%base=y%base) (hd : x/base=y/base) : x=y := by
  calc
    x = x % base + base * (x/base) := (Nat.mod_add_div _ _).symm
    _ = y := by rw [hm,hd,Nat.mod_add_div]

theorem vec_zip {n : ℕ} (f g : ℕ → ℕ) (hf : ∀ i < n, f i < base)
    (hg : ∀ i < n, g i < base) (op : ℕ → ℕ → ℕ)
    (md : ∀ x y, op x y % base = op (x%base) (y%base))
    (dv : ∀ x y, op x y / base = op (x/base) (y/base))
    (sm : ∀ x y, x < base → y < base → op x y < base) :
    op (vec n f) (vec n g) = vec n (fun i => op (f i) (g i)) := by
  induction n generalizing f g with
  | zero =>
    have z := dv 0 0
    rw [Nat.zero_div, Nat.div_eq_of_lt (sm _ _ (by decide) (by decide))] at z
    exact z.symm
  | succ n ih =>
    have a := hf 0 (by omega)
    have b := hg 0 (by omega)
    have c := sm _ _ a b
    apply eq_base
    · rw [md,vec_mod _ _ a,vec_mod _ _ b,vec_mod _ _ c]
    · rw [dv,vec_div _ _ a,vec_div _ _ b,vec_div _ _ c]
      exact ih _ _ (fun i hi => hf (i+1) (by omega)) (fun i hi => hg (i+1) (by omega))

theorem vec_and {n : ℕ} (f g : ℕ → ℕ) (hf : ∀ i < n, f i < base)
    (hg : ∀ i < n, g i < base) :
    vec n f &&& vec n g = vec n (fun i => f i &&& g i) :=
  vec_zip f g hf hg (· &&& ·) (fun _ _ => Nat.and_mod_two_pow)
    (fun _ _ => Nat.and_div_two_pow) (fun x _ _ h => Nat.and_lt_two_pow x h)

theorem vec_xor {n : ℕ} (f g : ℕ → ℕ) (hf : ∀ i < n, f i < base)
    (hg : ∀ i < n, g i < base) :
    vec n f ^^^ vec n g = vec n (fun i => f i ^^^ g i) :=
  vec_zip f g hf hg (· ^^^ ·) (fun _ _ => Nat.xor_mod_two_pow)
    (fun _ _ => Nat.xor_div_two_pow) (fun _ _ h k => Nat.xor_lt_two_pow h k)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000
def H : ℕ := 2^87

theorem constant (k : ℕ) : k * ones = vec 1000 (fun _ => k) := by
  have e : ones = vec 1000 (fun _ => 1) := by decide +kernel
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
    rw [Nat.and_div_two_pow,Nat.div_self (by decide : 0 < (2:ℕ)^87),Nat.and_one_is_mod]
    exact Nat.mod_eq_of_lt (by unfold base at h; omega)
  have e := Nat.mod_add_div v H
  rw [em,zero_add,ed] at e
  change v = _
  rw [← e]
  unfold H base at *
  split <;> omega

def indicator (f g : ℕ → ℕ) (i : ℕ) : ℕ := if f i ≤ g i then 1 else 0

theorem flags (f g : ℕ → ℕ) (hf : ∀ i < 1000, f i < H) (hg : ∀ i < 1000, g i < H) :
    (flag + vec 1000 g - vec 1000 f) &&& flag = H * vec 1000 (indicator f g) := by
  unfold flag
  rw [Nat.shiftLeft_eq,one_mul]
  rw [← show H=(2:ℕ)^87 from rfl,constant,vec_add,vec_sub _ _ (fun i hi => (hf i hi).le.trans
    (Nat.le_add_right _ _))]
  have small : ∀ i < 1000, H + g i - f i < base := by
    intro i hi
    have := hg i hi
    unfold H base at *
    omega
  rw [vec_and _ _ small (fun _ _ => by decide : ∀ i < 1000, H < base),vec_mul]
  apply vec_congr
  intro i hi
  rw [bit_value (small i hi)]
  unfold indicator
  have a := hf i hi
  unfold H at *
  split <;> split <;> omega

theorem masks (f g : ℕ → ℕ) (hf : ∀ i < 1000, f i < H) (hg : ∀ i < 1000, g i < H) :
    let z := (flag + vec 1000 g - vec 1000 f) &&& flag
    z - z / 2^87 = vec 1000 (fun i => (H-1)*indicator f g i) := by
  dsimp only
  rw [flags f g hf hg, show (2:ℕ)^87=H from rfl,
    Nat.mul_div_cancel_left _ (by decide : 0 < H),← vec_mul, Nat.sub_mul, one_mul]

theorem pick_eq (f g : ℕ → ℕ) (hf : ∀ i < 1000, f i < H) (hg : ∀ i < 1000, g i < H) :
    pick (vec 1000 f) (vec 1000 g) = vec 1000 (fun i => max (f i) (g i)) := by
  have hf' : ∀ i < 1000, f i < base := fun i hi => (hf i hi).trans (by decide)
  have hg' : ∀ i < 1000, g i < base := fun i hi => (hg i hi).trans (by decide)
  have sm : ∀ i < 1000, f i ^^^ g i < base := fun i hi =>
    Nat.xor_lt_two_pow (hf' i hi) (hg' i hi)
  have ms : ∀ i < 1000, (H-1)*indicator f g i < base := by
    intro i _
    unfold indicator
    split <;> decide
  unfold pick ge
  dsimp only
  rw [Nat.shiftRight_eq_div_pow]
  rw [masks f g hf hg,vec_xor f g hf' hg',vec_and _ _ sm ms,
    vec_xor _ _ hf' (fun i hi => Nat.and_lt_two_pow _ (ms i hi))]
  apply vec_congr
  intro i hi
  unfold indicator
  split
  next h =>
    rw [mul_one, H, Nat.and_two_pow_sub_one_of_lt_two_pow
      (Nat.xor_lt_two_pow (hf i hi) (hg i hi)),← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,
      max_eq_right h]
  next h => rw [mul_zero,Nat.and_zero,Nat.xor_zero,max_eq_left (le_of_not_ge h)]

#print axioms pick_eq
end RecordPacking.Simd
