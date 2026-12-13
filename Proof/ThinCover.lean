import ThinLift
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier OMA.S_oeis_a397260
set_option maxHeartbeats 2400000

def Cover (c p a : ℕ) : Prop :=
  ∀ m l : ℕ, 200000000≤m → m<c*10^(8+l) → p=m/10^(8-a+l) → A m < standard c*9^(6+l)

noncomputable def brief (c p a : ℕ) : Bool :=
  if marks c p (6-a) 0 0 = 0 then true else decide (marks c p (6-a) 0 1=0)

noncomputable def full_check (c p a : ℕ) : Prop :=
  ∀ s ∈ range 100, Matrix.read (marks c p (6-a) 0 1) s = 0 ∨
    (s ∈ Matrix.codes ∧ ∀ k ∈ range 10, Simd.dot (headCost c p (5-a) 1)
      (Simd.backwards (Matrix.digits s k) 1000)<Matrix.enough c (standard c) 0 1)
noncomputable instance fullDec (c p a : ℕ) : Decidable (full_check c p a) := by
  unfold full_check
  infer_instance

theorem brief_ok {c p a : ℕ} (hc : c ∈ Ico 2 17) (ha : a≤6) (hs : p<16000000)
    (ok : brief c p a=true) : Cover c p a := by
  intro m l hm hu hp
  rw [show 8-a+l=l+2+(6-a) by omega] at hp
  unfold brief at ok
  split at ok
  next e =>
    apply through_two (z:=0) hc hm hu hp hs (by omega) (by decide : 0≤2)
    rw [e,Matrix.read,Nat.shiftRight_eq_div_pow,Nat.zero_div,Nat.zero_mod]
  next =>
    apply through_two (z:=0) hc hm hu hp hs (by omega) (by decide : 1≤2)
    rw [of_decide_eq_true ok,Matrix.read,Nat.shiftRight_eq_div_pow,Nat.zero_div,Nat.zero_mod]

theorem full_ok {c p a : ℕ} (hc : c ∈ Ico 2 17) (ha : a≤5) (hs : p<16000000)
    (ok : full_check c p a) : Cover c p a := by
  intro m l hm hu hp
  rcases ok (m%100) (mem_range.mpr (by omega)) with h|⟨cod,t⟩
  · rw [show 8-a+l=l+2+(6-a) by omega] at hp
    exact through_two (z:=0) hc hm hu hp hs (by omega) (by decide : 1≤2) h
  rw [show 8-a+l=l+3+(5-a) by omega] at hp
  exact through_three (z:=0) hc hm hu hp hs (by omega) (by decide : 1≤2)
    cod (t _ (mem_range.mpr (by omega)))

theorem branch {c p a : ℕ} (hc : c ∈ Ico 2 17)
    (ha : a<6) (hs : p<1600000) (L : List ℕ)
    (pass : ∀ i ∈ range 10, (p*10+i) ∈ L ∨ brief c (p*10+i) (a+1) = true)
    (later : ∀ u ∈ L, Cover c u (a+1)) : Cover c p a := by
  intro m l hm hu hp
  let v := m/10^(8-(a+1)+l)
  have e : p=v/10 := by
    unfold v
    rw [hp,show 8-a+l=8-(a+1)+l+1 by omega,pow_succ 10 (8-(a+1)+l),
      Nat.div_div_eq_div_mul]
  have t := pass (v%10) (mem_range.mpr (by omega))
  rw [show p*10+v%10=v by omega] at t
  rcases t with y|y
  · exact later v y m l hm hu rfl
  exact brief_ok hc (by omega) (by omega) y m l hm hu rfl

theorem full_band {c : ℕ} (hc : 3≤c) (h : Cover c (c-1) 0) :
    Matrix.Band c (standard c) 8 := by
  intro m l _ lo hi
  have pos : 0 < 10^(8+l) := by positivity
  have a := (Nat.le_div_iff_mul_le pos).mpr lo
  have b := (Nat.div_lt_iff_lt_mul pos).mpr hi
  have size : 200000000≤m :=
    (Nat.mul_le_mul (by omega : 2≤c-1)
      (Nat.pow_le_pow_right (by decide : 0<10) (by omega : 8≤8+l))).trans lo
  exact h _ _ size hi (by rw [Nat.sub_zero]; omega)

#print axioms brief_ok
#print axioms full_ok
#print axioms full_band
end RecordPacking.Thin