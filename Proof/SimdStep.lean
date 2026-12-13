import SimdHead
namespace RecordPacking.Simd
open OMA.S_oeis_a397260

def revenue (t j : ℕ) (u b : ℕ → ℕ) (i : ℕ) := max (price t (u i) j) (b i)

theorem step_eq (t j : ℕ) (u b : ℕ → ℕ) (ht : t<10^14) (hj : j<14)
    (pos : ∀ i < 1000, 0<u i) (sm : ∀ i < 1000, u i ≤ 20000000)
    (hb : ∀ i < 1000, b i ≤ 9^14) :
    step t (vec 1000 u) (vec 1000 (fun i => remain t (u i) (j+1)))
      (vec 1000 (fun i => digProd (head t (u i) (j+1)))) (vec 1000 b) j =
    (vec 1000 (fun i => remain t (u i) j),vec 1000 (fun i => digProd (head t (u i) j)),
      vec 1000 (revenue t j u b)) := by
  have rr (i : ℕ) (_hi : i<1000) : remain t (u i) j < H :=
    (Nat.mod_le _ _).trans_lt (ht.trans (by decide))
  have pp (i : ℕ) (_hi : i<1000) : prior (head t (u i) j) < H := by
    have a := (prior_le _).trans (max_le_max_left 1 (Short.simple_bound (head t (u i) j)))
    have v : head t (u i) j ≤ t := Nat.div_le_self _ _
    unfold H
    omega
  have p1 : ones &&& ge (10^j * vec 1000 u) ((t+1)*ones) =
      vec 1000 (fun i => if head t (u i) j < 1 then 1 else 0) := by
    simpa only [Nat.div_one] using high t j u ht hj pos sm 1 (by decide)
  have prior' := prev_vec t j u ht hj pos sm
  dsimp only at prior'
  unfold step
  dsimp only
  rw [d_step t j u ht hj pos sm]
  dsimp only
  rw [p1,prior',vec_add]
  refine congrArg (Prod.mk _) ?_
  apply congrArg₂ Prod.mk
  · apply vec_congr
    intro i _
    exact next_dp _
  · rw [← take,constant,take_eq _ _ _ (fun _ _ => by decide) rr pp,vec_mul]
    exact pick_eq (fun i => price t (u i) j) b
      (fun i hi => (price_le ht (pos i hi) hj.le).trans_lt (by decide))
      (fun i hi => (hb i hi).trans_lt (by decide))

#print axioms step_eq
end RecordPacking.Simd
