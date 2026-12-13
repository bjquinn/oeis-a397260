import FrontierHigh
namespace RecordPacking.Short.Fixed.Frontier
open Finset OMA.S_oeis_a397260

def FiniteBand (a b T z : ℕ) : Prop :=
  ∀ k : ℕ, 6 ≤ k → k < 15 → ∀ m : ℕ, floorAt z k*10^k ≤ m →
    m < a*10^k-b → A m < T*9^(k-2)

def Small : Prop :=
  FiniteBand 8 2 747 4 ∧ FiniteBand 16 4 1017 5 ∧ FiniteBand 10 4 846 5 ∧
  FiniteBand 6 12 582 3 ∧ FiniteBand 10 2 972 5

theorem finish {a b T z : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 16)
    (hb : b ≤ 12) (ht : 582 ≤ T) (hz : 3 ≤ z)
    (early : ∀ m t : ℕ, 0 < m → m < z*10^(t+7) → A m < T*9^(t+5))
    (lower : ∀ t : ℕ, T*9^t ≤ A (a*10^(t+2)-b))
    (cert : FiniteBand a b T z) (safe : Safe a b T) (bulk : Bulk) (deep : Deep) (edge : Edges) {k : ℕ} (hk : 6 ≤ k) :
    IsRecord (a*10^k-b) := by
  have pos := (Nat.pow_le_pow_right (by decide : 0 < 10) hk).trans
    (Nat.le_mul_of_pos_left _ ha)
  refine ⟨by omega,?_⟩
  intro m hm ml
  have cost := lower (k-2)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ k)] at cost
  by_cases low : m < floorAt z k*10^k
  · apply lt_of_lt_of_le _ cost
    by_cases sk : k < 6
    · rw [floorAt,if_pos sk,one_mul] at low
      have sg := global_bound hm low
      have cmp := Nat.mul_le_mul_right (9^(k-2)) ht
      have g : 0 < (9:ℕ)^(k-2) := by positivity
      rw [show 9^k=9^(k-2)*9^2 by rw [← pow_add,Nat.sub_add_cancel (by omega : 2 ≤ k)]] at sg
      omega
    by_cases eq : k = 6
    · subst k
      exact (double_range (t:=0) hm low).trans_le (Nat.mul_le_mul_right _ ht)
    rw [floorAt,if_neg sk,if_neg eq] at low
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 7 ≤ k by omega)
    rw [show 7+t-2=t+5 by omega]
    rw [add_comm 7 t] at low
    exact early m t hm low
  apply lt_of_lt_of_le _ cost
  by_cases sm : k < 15
  · exact cert k hk sm m (le_of_not_gt low) ml
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt sm)
  rw [floorAt,if_neg (by omega : ¬ 15+l < 6),if_neg (by omega : ¬ 15+l = 6)] at low
  rw [show 15+l-2=13+l by omega]
  exact high ha' hb hz bulk deep edge safe (le_of_not_gt low) hm ml

theorem suffices_all (small : Small) (bulk : Bulk) (deep : Deep) (edge : Edges) : Target := by
  obtain ⟨h8,h16,h4,h6,h2⟩ := small
  obtain ⟨t8,t16,t4,t6,t2⟩ := prices
  obtain ⟨s8,s16,s4,s6,s2⟩ := Strips.first_scales
  have weak (T : ℕ) (ht : 846 ≤ T) (m t : ℕ) (hm : 0 < m) (hi : m < 5*10^(t+7)) :
      A m < T*9^(t+5) := (five_range hm hi).trans_le (Nat.mul_le_mul_right _ ht)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro k
    by_cases h : k < 6
    · exact s8 k h
    refine finish (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ _ => four_range) ?_ h8 t8 bulk deep edge (by omega)
    intro t
    have z := lower_eight (t+1)
    rw [pow_succ 9 t] at z
    exact le_trans (by ring_nf; omega) z
  · intro k
    by_cases h : k < 6
    · exact s16 k h
    refine finish (by decide) (by decide) (by decide) (by decide) (by decide)
      (weak _ (by decide)) ?_ h16 t16 bulk deep edge (by omega)
    intro t
    have z := lower_sixteen (t+1)
    rw [pow_succ 9 t] at z
    exact le_trans (by ring_nf; omega) z
  · intro k hk
    by_cases h : k < 7
    · exact s4 k hk h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm 1 j,pow_succ']
    refine finish (by decide) (by decide) (by decide) (by decide) (by decide)
      (weak _ (by decide)) ?_ h4 t4 bulk deep edge (by omega)
    intro t
    have z := lower_four (t+1)
    rw [pow_succ' 10 (t+2),pow_succ 9 t] at z
    exact le_trans (by ring_nf; omega) z
  · intro k hk
    by_cases h : k < 6
    · exact s6 k hk h
    exact finish (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ _ => three_range) lower_six h6 t6 bulk deep edge (by omega)
  · intro k hk
    by_cases h : k < 7
    · exact s2 k (by omega) h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ k)
    rw [add_comm 1 j,pow_succ']
    refine finish (by decide) (by decide) (by decide) (by decide) (by decide)
      (weak _ (by decide)) ?_ h2 t2 bulk deep edge (by omega)
    intro t
    have z := lower_two (t+2)
    rw [pow_succ' 10 (t+2),pow_add 9 t 2] at z
    exact le_trans (by ring_nf; omega) z

#print axioms suffices_all
end RecordPacking.Short.Fixed.Frontier
