import ThinDense
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier OMA.S_oeis_a397260
set_option maxHeartbeats 2500000

abbrev Lookup := List (ℕ × ℕ)

def bits (p : ℕ) : Lookup → ℕ
  | [] => 0
  | (q,u)::xs => if p=q then u else bits p xs

theorem has_bits {p r : ℕ} {xs : Lookup} (h : (bits p xs).testBit r = true) :
    ∃ v : ℕ, (p,v) ∈ xs ∧ v.testBit r = true := by
  induction xs with
  | nil => simp [bits] at h
  | cons head xs ih =>
    obtain ⟨q,u⟩ := head
    rw [bits] at h
    split at h
    next e => exact ⟨u,by simp [e],h⟩
    next =>
      obtain ⟨v,a,b⟩ := ih h
      exact ⟨v,List.mem_cons_of_mem _ a,b⟩

def Region (xs : Lookup) (c p a : ℕ) : Prop :=
  ∀ m l : ℕ, 200000000≤m → m<c*10^(8+l) → p=m/10^(8-a+l) →
  (bits (m/10^(3+l)) xs).testBit (m%1000) = false → A m < standard c*9^(6+l)

noncomputable def screen (xs : Lookup) (c p a : ℕ) : Prop :=
  ∀ s ∈ range 100, Matrix.read (marks c p (6-a) 0 1) s = 0 ∨
   ∀ k ∈ range 10, (a=5 ∧ (bits p xs).testBit (k*100+s)=true) ∨
    (s ∈ allowed ∧ fine c p (5-a) 1 (k*100+s)<Matrix.enough c (standard c) 0 1)

noncomputable instance screenDec (xs : Lookup) (c p a : ℕ) : Decidable (screen xs c p a) := by
  unfold screen
  infer_instance

theorem screen_ok {xs : Lookup} {c p a : ℕ} (hc : c ∈ Ico 2 17) (ha : a≤5) (hs : p<16000000)
    (ok : screen xs c p a) : Region xs c p a := by
  intro m l hm hu hp out
  rcases ok (m%100) (mem_range.mpr (by omega)) with h|t
  · rw [show 8-a+l=l+2+(6-a) by omega] at hp
    exact through_two (z:=0) hc hm hu hp hs (by omega) (by decide : 1≤2) h
  have v := t (m%1000/100) (mem_range.mpr (by omega))
  rw [show m%1000/100*100+m%100=m%1000 by omega] at v
  rcases v with ⟨rfl,h⟩|⟨cod,u⟩
  · rw [hp] at h
    change (bits (m/10^(3+l)) xs).testBit (m%1000) = true at h
    rw [h] at out
    contradiction
  rw [show 8-a+l=l+3+(5-a) by omega] at hp
  exact fine_bound (z:=0) hc hm hu hp hs (by omega) (by decide : 1≤2) cod u

theorem twig {xs : Lookup} {c p a : ℕ} (hc : c ∈ Ico 2 17)
    (ha : a<6) (hs : p<1600000) (L : List ℕ)
    (pass : ∀ i ∈ range 10, (p*10+i) ∈ L ∨ brief c (p*10+i) (a+1) = true)
    (later : ∀ u ∈ L, Region xs c u (a+1)) : Region xs c p a := by
  intro m l hm hu hp out
  let v := m/10^(8-(a+1)+l)
  have e : p=v/10 := by
    unfold v
    rw [hp,show 8-a+l=8-(a+1)+l+1 by omega,pow_succ 10 (8-(a+1)+l),
      Nat.div_div_eq_div_mul]
  have t := pass (v%10) (mem_range.mpr (by omega))
  rw [show p*10+v%10=v by omega] at t
  rcases t with y|y
  · exact later v y m l hm hu rfl out
  exact brief_ok hc (by omega) (by omega) y m l hm hu rfl

theorem root_bound {xs : Lookup} {c m l : ℕ} (h : Region xs c (c-1) 0)
    (low : 200000000≤m) (lo : (c-1)*10^(8+l) ≤ m) (hi : m<c*10^(8+l))
    (out : (bits (m/10^(3+l)) xs).testBit (m%1000) = false) :
    A m < standard c*9^(6+l) := by
  have pos : 0 < 10^(8+l) := by positivity
  have a := (Nat.le_div_iff_mul_le pos).mpr lo
  have b := (Nat.div_lt_iff_lt_mul pos).mpr hi
  exact h _ _ low hi (by rw [Nat.sub_zero]; omega) out

#print axioms screen_ok
#print axioms twig
#print axioms root_bound
end RecordPacking.Thin