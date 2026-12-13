import FixedPrefix
namespace RecordPacking.Short.Fixed
open Finset OMA.S_oeis_a397260

def ProjectedTest (p r c e T : ℕ) : Prop :=
  ∃ B j R U : ℕ, 1 ≤ B ∧ B ≤ 2 ∧ c ≤ 10*B ∧ j ≤ 4 ∧
    FourRow c R (Ico 10 100) ∧
    FourRow c U ((Ico 10 100).filter (fun a => a*B < 10*c)) ∧
    4*9^5 * (paired p r c e + ∑ q ∈ Ico 3 (B*10^(j+3)), allowance p r c e q) +
      9*((4*U+5*R)*5^j*9^(12-j)) < 4*9^5*9*(T*9^13)

theorem projected_bound {m p r c e l T : ℕ}
    (hm : 0 < m) (hc : 0 < c) (hp : p=m/10^(3+l)) (hr : r=m%10^3)
    (he : m+e < c*10^(15+l)) (hs : 10^12 ≤ p)
    (cert : ProjectedTest p r c e T) :
    A m < T*9^(13+l) := by
  obtain ⟨B,j,R,U,hB,hB',hbc,hj,full,first,margin⟩ := cert
  have low : 3 ≤ B*10^(j+3) := by
    have v : (10:ℕ)^3 ≤ 10^(j+3) := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.le_mul_of_pos_left (10^(j+3)) hB
    omega
  have high : B*10^(j+3) ≤ p := by
    have v : (10:ℕ)^(j+3) ≤ 10^8 := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.mul_le_mul hB' v).trans (le_trans (by decide : 2*10^8 ≤ 10^12) hs)
  have hk : m < c*10^(12-j+l+j+3) := by
    rw [show 12-j+l+j+3=15+l by omega]
    exact (Nat.le_add_right _ _).trans_lt he
  refine verify_piece hm hc hk hbc low full first (fun q => allowance p r c e q * 9^l)
    (pair_projection hp hr he (by omega)) ?_ ?_
  · intro q h
    obtain ⟨a,b⟩ := mem_Ico.mp h
    exact projection hp hr he (by omega) (b.le.trans high)
  · rw [← sum_mul]
    convert Nat.mul_lt_mul_of_pos_right margin (by positivity : 0 < 9^l) using 1 <;> ring

def HeadTest (p r c e T : ℕ) : Prop :=
  ∃ j ≤ 4,
    100 * (paired p r c e + ∑ q ∈ Ico 3 (B c*10^(j+3)), allowance p r c e q) +
      cap100 c * 5^(j+3) * 9^(13-j) < 100 * (T * 9^14)

theorem head_implies {c p r e T : ℕ} (hc : c ∈ Ico 2 17)
    (test : HeadTest p r c e T) : ProjectedTest p r c e T := by
  obtain ⟨j,hj,h⟩ := test
  obtain ⟨hR,hU,b⟩ := fifteen_rows c hc
  have hB : 1 ≤ B c ∧ B c ≤ 2 ∧ c ≤ 10*B c := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp hc
    unfold B; split <;> omega
  refine ⟨B c,j,full c,top c,hB.1,hB.2.1,hB.2.2,hj,hR,hU,?_⟩
  have u := Nat.mul_le_mul_right (9 * 5^j * 9^(12-j)) b
  rw [show 13-j=12-j+1 by omega, pow_succ 9 (12-j),pow_add 5 j] at h
  linarith only [h,u]

#print axioms projected_bound
#print axioms head_implies
end RecordPacking.Short.Fixed
