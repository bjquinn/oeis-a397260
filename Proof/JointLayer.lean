import JointFibre
import RowCosts
namespace RecordPacking.Paired
open Finset OMA.S_oeis_a397260

def JointRow (m c R : ℕ) (L : Finset ℕ) : Prop :=
  ∃ (g M v : ℕ → ℕ) (f : ℕ → ℕ → ℕ → ℕ),
    (∀ a ∈ L, 0 < a ∧ 0 < g a ∧ g a*c ≤ a*a) ∧
    (∀ q y : ℕ, y < 100 → q*y%100=m%100 → chunk 2 y ≤ v (q%100)) ∧
    (∀ a ∈ L, ∀ i < 10^4, ∀ q : ℕ, f a i (q%100) ≤ f a (i+1) (q%100) ∧
      f a (i+1-g a) ((q+1)%100) + chunk 4 i * v (q%100) ≤ f a (i+1) (q%100)) ∧
    (∀ a ∈ L, ∀ q : ℕ, f a (10^4) (q%100) ≤ M a) ∧
    (∑ a ∈ L, digProd a * M a) ≤ R

theorem joint_layer {s L : Finset ℕ} {l j m c R : ℕ}
    (hm : 0 < m) (hc : 0 < c) (hk : m < c*10^(l+j+4))
    (dis : j+6 ≤ l) (row : JointRow m c R L)
    (hd : ∀ d ∈ s, d ∣ m) (hs : ∀ d ∈ s, d / 10^l ∈ L) :
    9^7 * (∑ d ∈ s, digProd d) ≤ R*5^j*9^(l+1) := by
  obtain ⟨g,M,v,f,ha,weights,step,top,lim⟩ := row
  have aux : (∑ d ∈ s, digProd d) * 9^(j+7) ≤
      (∑ a ∈ L, digProd a * M a) * (45^j * 9^(l+1)) := by
    rw [← sum_fiberwise_of_maps_to hs digProd, sum_mul, sum_mul]
    apply sum_le_sum
    intro a h
    obtain ⟨ha', hg, hgap⟩ := ha a h
    let I := Ico (a*10^j) ((a+1)*10^j)
    let S := s.filter (fun d => d / 10^l = a)
    have hmap : ∀ d ∈ S, slot d (j+3) (l+1) / 10^4 ∈ I := by
      intro d k
      apply mem_Ico.mpr
      have := (mem_filter.mp k).2
      rw [← Nat.le_div_iff_mul_le (by positivity), ← Nat.div_lt_iff_lt_mul (by positivity),
        four_prefix]
      omega
    rw [← sum_fiberwise_of_maps_to hmap digProd, sum_mul]
    calc
      _ ≤ ∑ u ∈ I, M a * digProd u * 9^(l+1) := by
        apply sum_le_sum
        intro u k
        have hu : 0 < u := lt_of_lt_of_le (by positivity) (mem_Ico.mp k).1
        exact joint_fibre hm hc hk dis hu (mem_Ico.mp k).1 hg hgap v (f a)
          weights (step a h) (top a h)
          (fun d hd' => hd d (mem_filter.mp (mem_filter.mp hd').1).1)
          (fun d hd' => (mem_filter.mp hd').2)
      _ = _ := by
        unfold I
        rw [← sum_mul, ← mul_sum, mass _ _ ha']
        ring
  have u := aux.trans (Nat.mul_le_mul_right _ lim)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 9^j)
  rw [show (45:ℕ)^j=5^j*9^j by rw [←mul_pow]; rfl] at u
  ring_nf at u ⊢
  exact u

#print axioms joint_layer
end RecordPacking.Paired
