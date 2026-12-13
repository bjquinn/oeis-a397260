import SimdVec
namespace RecordPacking.Simd

theorem take_eq (f g v : ℕ → ℕ) (hf : ∀ i < 1000, f i < H)
    (hg : ∀ i < 1000, g i < H) (hv : ∀ i < 1000, v i < H) :
    take (vec 1000 f) (vec 1000 g) (vec 1000 v) =
      vec 1000 (fun i => if g i ≤ f i then v i else 0) := by
  have ms : ∀ i < 1000, (H-1)*indicator g f i < base := by
    intro i _
    unfold indicator
    split <;> decide
  unfold take ge
  dsimp only
  rw [Nat.shiftRight_eq_div_pow,masks g f hg hf,
    vec_and _ _ (fun i hi => (hv i hi).trans (by decide : H<base)) ms]
  apply vec_congr
  intro i hi
  unfold indicator
  split
  · rw [mul_one,H,Nat.and_two_pow_sub_one_of_lt_two_pow (hv i hi)]
  · rw [mul_zero,Nat.and_zero]

def subIf (r z : ℕ) := r - if z ≤ r then z else 0
def addIf (r z a b : ℕ) := a + if z ≤ r then b else 0

theorem peel_eq (q p r a : ℕ → ℕ) (k : ℕ)
    (hq : ∀ i < 1000, k*q i < H) (hp : ∀ i < 1000, k*p i < H)
    (hr : ∀ i < 1000, r i < H) :
    peel (vec 1000 q) (vec 1000 p) (vec 1000 r) (vec 1000 a) k =
      (vec 1000 (fun i => subIf (r i) (k*q i)),
       vec 1000 (fun i => addIf (r i) (k*q i) (a i) (k*p i))) := by
  rw [peel,vec_mul,vec_mul,take_eq _ _ _ hr hq hq,take_eq _ _ _ hr hq hp,
    vec_add,vec_sub _ _ (by intro i hi; split <;> omega)]
  rfl

theorem recover_digit {q r p : ℕ} (_hq : 0 < q) (hr : r < 10*q) :
    let s := subIf r (8*q)
    let t := subIf s (4*q)
    let u := subIf t (2*q)
    let b := addIf r (8*q) 0 (8*p)
    let c := addIf s (4*q) b (4*p)
    let d := addIf t (2*q) c (2*p)
    subIf u (1*q) = r%q ∧ addIf u (1*q) d (1*p) = r/q*p := by
  have part {n : ℕ} (l : n*q≤r) (h : r<(n+1)*q) : r%q=r-n*q ∧ r/q=n := by
    have e := Nat.div_eq_of_lt_le l h
    have m := Nat.mod_add_div r q
    rw [e,mul_comm q n] at m
    exact ⟨by omega,e⟩
  dsimp only [subIf,addIf]
  split_ifs <;> first | omega | skip
  · have a := part (n:=9) (by omega) (by omega)
    rw [a.1,a.2]
    omega
  · have a := part (n:=8) (by omega) (by omega)
    rw [a.1,a.2]
    omega
  · have a := part (n:=7) (by omega) (by omega)
    rw [a.1,a.2]
    omega
  · have a := part (n:=6) (by omega) (by omega)
    rw [a.1,a.2]
    omega
  · have a := part (n:=5) (by omega) (by omega)
    rw [a.1,a.2]
    omega
  · have a := part (n:=4) (by omega) (by omega)
    rw [a.1,a.2]
    omega
  · have a := part (n:=3) (by omega) (by omega)
    rw [a.1,a.2]
    omega
  · have a := part (n:=2) (by omega) (by omega)
    rw [a.1,a.2]
    omega
  · have a := part (n:=1) (by omega) (by omega)
    rw [a.1,a.2]
    omega
  · have a := part (n:=0) (by omega) (by omega)
    rw [a.1,a.2]
    omega

#print axioms take_eq
#print axioms recover_digit
end RecordPacking.Simd
