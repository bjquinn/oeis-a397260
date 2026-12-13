import FoldBranch
namespace RecordPacking.Thin
open OMA.S_oeis_a397260 Simd Finset
set_option maxHeartbeats 1800000
variable (W : ℕ)

def price (top q j : ℕ) :=
  9^j * (if remain top q j ≤ (W-2) then prior (head top q j) else 0)

def Limit (top q j b : ℕ) : Prop :=
  b ≤ 9^14 ∧ ∀ x, head (top-(W-1)) q j ≤ x → x < head top q j → digProd x * 9^j ≤ b

theorem price_le {top q j : ℕ} (bound : top<10^14) (hq : 0<q) (hj : j≤14) :
    price W top q j ≤ 9^14 := by
  have a := product_limit (head_lt bound hq hj)
  have b : prior (head top q j) ≤ 9^(14-j) :=
    (prior_le _).trans (max_le (by exact Nat.one_le_pow _ _ (by decide)) a)
  rw [price]
  split
  · exact (Nat.mul_le_mul_left _ b).trans_eq (by rw [← pow_add,Nat.add_sub_of_le hj])
  · simp

theorem advance {top q j b : ℕ} (bound : top<10^14) (hq : 0<q) (hj : j≤14)
    (hb : Limit W top q (j+1) b) :
    Limit W top q j (max (price W top q j) b) := by
  refine ⟨max_le (price_le W bound hq hj) hb.1,?_⟩
  intro x lo hi
  by_cases e : x/10 = head top q j / 10
  · have low : (top-(W-1)) / (10^j*q) < top / (10^j*q) := lo.trans_lt hi
    have u := (Nat.div_lt_iff_lt_mul (by positivity : 0<10^j*q)).mp low
    have r : remain top q j ≤ (W-2) := by
      have v := Nat.mod_add_div top (10^j*q)
      rw [mul_comm (10^j*q)] at v
      unfold remain
      omega
    apply le_max_of_le_left
    rw [price,if_pos r,mul_comm]
    exact Nat.mul_le_mul_left _ (prev_le e hi)
  · apply le_max_of_le_right
    have t := hb.2 (x/10) (by rw [next_head]; omega) (by rw [next_head]; omega)
    have k := digProd_suffix_bound x 1
    rw [pow_one,pow_one] at k
    rw [pow_succ' 9,← mul_assoc] at t
    exact (Nat.mul_le_mul_right _ k).trans t

def step (top unit rem p best j : Nat) : Nat × Nat × Nat :=
  let q := 10^j * unit
  let s := digit q p rem
  let t1 := s.1
  let v := s.2
  let prior := v - (p &&& ge v p) + (ones &&& ge q ((top/2+1)*ones))
  let candidate := 9^j * (prior &&& ge ((W-2)*ones) t1)
  (t1, v + (ones &&& ge q ((top+1)*ones)), pick candidate best)

def revenue (t j : ℕ) (u b : ℕ → ℕ) (i : ℕ) := max (price W t (u i) j) (b i)

theorem step_eq (hW : W≤1000000) (t j : ℕ) (u b : ℕ → ℕ) (ht : t<10^14) (hj : j<14)
    (pos : ∀ i < 1000, 0<u i) (sm : ∀ i < 1000, u i ≤ 20000000)
    (hb : ∀ i < 1000, b i ≤ 9^14) :
    step W t (vec 1000 u) (vec 1000 (fun i => remain t (u i) (j+1)))
      (vec 1000 (fun i => digProd (head t (u i) (j+1)))) (vec 1000 b) j =
    (vec 1000 (fun i => remain t (u i) j),vec 1000 (fun i => digProd (head t (u i) j)),
      vec 1000 (revenue W t j u b)) := by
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
  · rw [← take,constant,take_eq _ _ _ (fun _ _ => by unfold H; omega) rr pp,vec_mul]
    exact pick_eq (fun i => price W t (u i) j) b
      (fun i hi => (price_le W ht (pos i hi) hj.le).trans_lt (by decide))
      (fun i hi => (hb i hi).trans_lt (by decide))

def Covers (t q v : ℕ) : Prop :=
  v ≤ 9^14 ∧ ∀ p, t-(W-1) ≤ p → p ≤ t → digProd (p/q) ≤ v

theorem run_ok (hW : W≤1000000) (t j : ℕ) (u b : ℕ → ℕ) (ht : t<10^14) (hj : j≤14)
    (pos : ∀ i < 1000, 0<u i) (sm : ∀ i < 1000, u i ≤ 20000000)
    (hb : ∀ i < 1000, Limit W t (u i) j (b i)) :
    ∃ f : ℕ → ℕ, iter (step W t (vec 1000 u)) pick j (vec 1000 (fun i => remain t (u i) j))
      (vec 1000 (fun i => digProd (head t (u i) j))) (vec 1000 b) = vec 1000 f ∧
      ∀ i < 1000, Covers W t (u i) (f i) := by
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
    have hl : head (t-(W-1)) (u i) 0 ≤ p/u i := by
      rw [head,pow_zero,one_mul]
      exact Nat.div_le_div_right lo
    have h : p/u i ≤ head t (u i) 0 := by rw [he]; exact Nat.div_le_div_right up
    rcases h.eq_or_lt with e|e
    · rw [e]; exact le_max_left _ _
    · apply le_max_of_le_right
      simpa only [pow_zero,mul_one] using (hb i hi).2 _ hl e
  | succ j ih =>
    rw [iter_succ,step_eq W hW t j u b ht hj pos sm (fun i hi => (hb i hi).1)]
    exact ih (revenue W t j u b) (by omega)
      (fun i hi => advance W ht (pos i hi) (by omega) (hb i hi))


#print axioms run_ok
end RecordPacking.Thin
