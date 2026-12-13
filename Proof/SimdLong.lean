import SimdDigit
namespace RecordPacking.Simd

theorem dropSmall (r q : ℕ → ℕ) (h : ∀ i < 1000, r i < H) :
    ∀ i < 1000, subIf (r i) (q i) < H :=
  fun i hi => (Nat.sub_le _ _).trans_lt (h i hi)

theorem digit_eq (q p r : ℕ → ℕ) (pos : ∀ i < 1000, 0 < q i)
    (hq : ∀ i < 1000, 10*q i < H) (hp : ∀ i < 1000, 10*p i < H)
    (hr : ∀ i < 1000, r i < 10*q i) :
    digit (vec 1000 q) (vec 1000 p) (vec 1000 r) =
      (vec 1000 (fun i => r i % q i), vec 1000 (fun i => r i / q i * p i)) := by
  have q' (k : ℕ) (h : k≤10) (i : ℕ) (hi : i<1000) :=
    (Nat.mul_le_mul_right (q i) h).trans_lt (hq i hi)
  have p' (k : ℕ) (h : k≤10) (i : ℕ) (hi : i<1000) :=
    (Nat.mul_le_mul_right (p i) h).trans_lt (hp i hi)
  have h (i : ℕ) (hi : i<1000) := (hr i hi).trans (hq i hi)
  have h8 := dropSmall r (fun i => 8*q i) h
  have h4 := dropSmall _ (fun i => 4*q i) h8
  have h2 := dropSmall _ (fun i => 2*q i) h4
  have z : 0 = vec 1000 (fun _ => 0) := by simpa using constant 0
  unfold digit
  rw [z,peel_eq _ _ _ _ 8 (q' 8 (by decide)) (p' 8 (by decide)) h]
  dsimp only
  rw [peel_eq _ _ _ _ 4 (q' 4 (by decide)) (p' 4 (by decide)) h8]
  dsimp only
  rw [peel_eq _ _ _ _ 2 (q' 2 (by decide)) (p' 2 (by decide)) h4]
  dsimp only
  rw [peel_eq _ _ _ _ 1 (q' 1 (by decide)) (p' 1 (by decide)) h2]
  apply congrArg₂ Prod.mk
  · apply vec_congr
    intro i hi
    exact (recover_digit (p:=p i) (pos i hi) (hr i hi)).1
  · apply vec_congr
    intro i hi
    exact (recover_digit (p:=p i) (pos i hi) (hr i hi)).2

#print axioms digit_eq
end RecordPacking.Simd
