import Ribbon
import JointLayer

namespace RecordPacking.Ribbon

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

theorem rotate (f : ℕ → ℕ) (h : f 0 < base) :
    rot (vec 20 f) = vec 20 (fun i => f ((i+1)%20)) := by
  rw [rot,vec_div 19 _ h, vec_mod 19 _ h,vec_end 19 (fun i => f ((i+1)%20))]
  rw [show (2:ℕ)^532 = base^19 from pow_mul 2 28 19, mul_comm (f 0)]
  refine congrArg (fun x => x + base^19*f 0) ?_
  exact vec_congr fun i hi => by rw [Nat.mod_eq_of_lt (show i+1 < 20 by omega)]
end RecordPacking.Ribbon
