import SimdStep
namespace RecordPacking.Simd
open OMA.S_oeis_a397260
set_option maxRecDepth 1200
set_option maxHeartbeats 900000

def Covers (t q v : ℕ) : Prop :=
  v ≤ 9^14 ∧ ∀ p, t-999999 ≤ p → p ≤ t → digProd (p/q) ≤ v

noncomputable def iter (g : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ) (w : ℕ → ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ p b => w p b)
    (fun j prev r p b =>
      let z := g r p b j
      prev z.1 z.2.1 z.2.2)
theorem iter_zero (g : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ) (w : ℕ → ℕ → ℕ) (r p b : ℕ) : iter g w 0 r p b = w p b := by rfl
theorem iter_succ (g : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ) (w : ℕ → ℕ → ℕ) (j r p b : ℕ) :
    iter g w (j+1) r p b =
      let s := g r p b j
      iter g w j s.1 s.2.1 s.2.2 := by rfl

theorem run_ok (t j : ℕ) (u b : ℕ → ℕ) (ht : t<10^14) (hj : j≤14)
    (pos : ∀ i < 1000, 0<u i) (sm : ∀ i < 1000, u i ≤ 20000000)
    (hb : ∀ i < 1000, Limit t (u i) j (b i)) :
    ∃ f : ℕ → ℕ, iter (step t (vec 1000 u)) pick j (vec 1000 (fun i => remain t (u i) j))
      (vec 1000 (fun i => digProd (head t (u i) j))) (vec 1000 b) = vec 1000 f ∧
      ∀ i < 1000, Covers t (u i) (f i) := by
  induction j generalizing b with
  | zero =>
    have le (i : ℕ) (hi : i<1000) : digProd (head t (u i) 0) ≤ 9^14 :=
      product_limit (head_lt ht (pos i hi) (by decide : 0≤14))
    refine ⟨fun i => max (digProd (head t (u i) 0)) (b i),?_,?_⟩
    · rw [iter_zero,pick_eq _ _ (fun i hi => (le i hi).trans_lt (by decide))
        (fun i hi => (hb i hi).1.trans_lt (by decide))]
    intro i hi
    refine ⟨max_le (le i hi) (hb i hi).1,?_⟩
    intro p lo up
    have he : head t (u i) 0 = t / u i := by simp [head]
    have hl : head (t-999999) (u i) 0 ≤ p/u i := by
      rw [head,pow_zero,one_mul]
      exact Nat.div_le_div_right lo
    have h : p/u i ≤ head t (u i) 0 := by rw [he]; exact Nat.div_le_div_right up
    rcases h.eq_or_lt with e|e
    · rw [e]; exact le_max_left _ _
    · apply le_max_of_le_right
      simpa only [pow_zero,mul_one] using (hb i hi).2 _ hl e
  | succ j ih =>
    rw [iter_succ,step_eq t j u b ht hj pos sm (fun i hi => (hb i hi).1)]
    exact ih (revenue t j u b) (by omega)
      (fun i hi => advance ht (pos i hi) (by omega) (hb i hi))


#print axioms run_ok
end RecordPacking.Simd
