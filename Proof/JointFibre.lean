import ResiduePack
namespace RecordPacking.Paired
open Finset OMA.S_oeis_a397260

theorem slot_exact {d l j : ℕ} (h : j+6 ≤ l) :
    slot d (j+3) (l+1)=d/10^(l+1-(j+5)) := by
  unfold slot pad
  rw [show j+3+2=j+5 by omega]
  have pe : 10^(l+1)=10^(j+5)*10^(l+1-(j+5)) := by
    rw [← pow_add,Nat.add_sub_of_le (by omega)]
  rw [pe,← Nat.div_div_eq_div_mul]
  congr 1
  apply Nat.div_eq_of_lt_le
  · exact Nat.le_add_right _ _
  · rw [Nat.succ_mul]
    have : 0 < 10^(j+5) := by positivity
    omega

theorem any_start {g n M : ℕ} (hg : 0 < g) (F : ℕ → ℕ → ℕ) (w v x : ℕ → ℕ)
    (step : ∀ i < n, ∀ a : ℕ, F i (a%100) ≤ F (i+1) (a%100) ∧
      F (i+1-g) ((a+1)%100) + w i * v (a%100) ≤ F (i+1) (a%100))
    (top : ∀ a : ℕ, F n (a%100) ≤ M)
    (s : Finset ℕ) (hb : ∀ a ∈ s, x a < n)
    (sep : ∀ a ∈ s, ∀ b ∈ s, a < b → x b + g*(b-a) ≤ x a) :
    ∑ a ∈ s, w (x a) * v (a%100) ≤ M := by
  rcases eq_empty_or_nonempty s with h|h
  · simp [h]
  let q := s.min' h
  apply le_trans _ (top q)
  apply pack hg _ _ _ _ step s _ sep
  intro a ha
  have le : q ≤ a := min'_le s a ha
  refine ⟨le,?_⟩
  rcases le.eq_or_lt with eq|lt
  · rw [eq,Nat.sub_self,Nat.mul_zero,Nat.add_zero]
    exact hb a ha
  have hq : q ∈ s := min'_mem s h
  exact (sep q hq a ha lt).trans_lt (hb q hq)

theorem joint_fibre {s : Finset ℕ} {l j m c a u g M : ℕ}
    (hm : 0 < m) (hc : 0 < c) (hk : m < c*10^(l+j+4))
    (dis : j+6 ≤ l) (hu : 0 < u) (hua : a*10^j ≤ u)
    (hg : 0 < g) (hgap : g*c ≤ a*a)
    (v : ℕ → ℕ) (F : ℕ → ℕ → ℕ)
    (weights : ∀ q y : ℕ, y < 100 → q*y%100=m%100 → chunk 2 y ≤ v (q%100))
    (step : ∀ i < 10^4, ∀ q : ℕ, F i (q%100) ≤ F (i+1) (q%100) ∧
      F (i+1-g) ((q+1)%100) + chunk 4 i * v (q%100) ≤ F (i+1) (q%100))
    (top : ∀ q : ℕ, F (10^4) (q%100) ≤ M)
    (hd : ∀ d ∈ s, d ∣ m) (hf : ∀ d ∈ s, slot d (j+3) (l+1) / 10^4 = u) :
    (∑ d ∈ s, digProd d)*9^(j+7) ≤ M*digProd u*9^(l+1) := by
  let z := fun d => slot d (j+3) (l+1) % 10^4
  have he (d : ℕ) (h : d ∈ s) : slot d (j+3) (l+1) = u*10^4 + z d := by
    rw [← hf d h]
    exact (Nat.div_add_mod' _ _).symm
  let Q := fun d => m/d
  have eq (d : ℕ) (h : d ∈ s) : m = d * Q d := (Nat.mul_div_cancel' (hd d h)).symm
  have back (d : ℕ) (h : d ∈ s) : m / Q d = d := by
    have pos : 0 < Q d := Nat.div_pos (Nat.le_of_dvd hm (hd d h)) (Nat.pos_of_dvd_of_pos (hd d h) hm)
    exact Nat.div_eq_of_eq_mul_left pos (eq d h)
  have inj : Set.InjOn Q ↑s := by
    intro d h e k same
    rw [← back d h,same,back e k]
  let x := fun q => z (m/q)
  have packSum : ∑ q ∈ s.image Q, chunk 4 (x q)*v (q%100) ≤ M := by
    apply any_start hg F _ _ _ step top
    · intro q _
      exact Nat.mod_lt _ (by decide)
    intro q hq r hr lt
    obtain ⟨e,k,rfl⟩ := mem_image.mp hq
    obtain ⟨d,h,rfl⟩ := mem_image.mp hr
    have ord : d < e := by
      by_contra! le
      have : Q d ≤ Q e := Nat.div_le_div_left le (Nat.pos_of_dvd_of_pos (hd e k) hm)
      omega
    have ha : a*10^l ≤ d := by
      rw [← Nat.le_div_iff_mul_le (by positivity),← four_prefix d l j,hf d h,
        Nat.le_div_iff_mul_le (by positivity)]
      exact hua
    have gap := cofactor_gap hc hk (eq d h) (eq e k) ord ha hgap
    rw [he d h,he e k] at gap
    unfold x
    rw [back d h,back e k]
    omega
  rw [sum_image inj] at packSum
  refine le_trans ?_ (Nat.mul_le_mul_right (9^(l+1)) (Nat.mul_le_mul_right (digProd u) packSum))
  rw [sum_mul,sum_mul,sum_mul]
  apply sum_le_sum
  intro d h
  have big : 10^4 ≤ slot d (j+3) (l+1) := by rw [he d h]; omega
  have high : digProd (slot d (j+3) (l+1)) = digProd u * chunk 4 (z d) := by
    rw [chunk_spec 4 _ big,hf d h]
  have h2 : 10^2 ≤ d := by
    rw [slot_exact dis] at big
    exact le_trans (by decide : 10^2 ≤ (10:ℕ)^4) (big.trans (Nat.div_le_self _ _))
  have low := weights (Q d) (d%100) (Nat.mod_lt _ (by decide)) (by
    rw [Nat.mul_mod_mod,mul_comm,← eq d h])
  let b := l+1-(j+7)
  have split : 2+b=l+1-(j+5) := by unfold b; omega
  have upper := digProd_suffix_bound (d/10^2) b
  rw [Nat.div_div_eq_div_mul,← pow_add,split,← slot_exact dis,high] at upper
  change chunk 2 (d%10^2) ≤ v (Q d%100) at low
  have both := Nat.mul_le_mul upper low
  rw [← chunk_spec 2 d h2] at both
  have total : l+1=b+(j+7) := by unfold b; omega
  have pw : 9^(l+1)=9^b*9^(j+7) := by rw [← pow_add,← total]
  unfold x
  rw [back d h,pw]
  exact (Nat.mul_le_mul_right _ both).trans (by apply le_of_eq; ring)

#print axioms joint_fibre
end RecordPacking.Paired
