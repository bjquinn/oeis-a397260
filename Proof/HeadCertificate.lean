import RowCosts
namespace RecordPacking.Short
open Finset OMA.S_oeis_a397260

def HeadTest (p r c e T : ℕ) : Prop :=
  ∃ j ≤ 5,
    100 * (paired p r c e + ∑ q ∈ Ico 3 (B c*10^(j+3)), allowance p r c e q) +
      cap100 c * 5^(j+3) * 9^(18-j) < 100 * (T * 9^19)

theorem head_implies {c p r e T : ℕ} (hc : c ∈ Ico 2 17)
    (test : HeadTest p r c e T) : ProjectedTest p r c e T := by
  obtain ⟨j,hj,h⟩ := test
  obtain ⟨hR,hU,b⟩ := fifteen_rows c hc
  have hB : 1 ≤ B c ∧ B c ≤ 2 ∧ c ≤ 10*B c := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp hc
    unfold B; split <;> omega
  refine ⟨B c,j,full c,top c,hB.1,hB.2.1,hB.2.2,hj,hR,hU,?_⟩
  have u := Nat.mul_le_mul_right (9 * 5^j * 9^(17-j)) b
  rw [show 18-j=17-j+1 by omega, pow_succ 9 (17-j),pow_add 5 j] at h
  linarith only [h,u]

def HeadCover (a b T : ℕ) : Prop :=
  ∀ c : ℕ, 2 ≤ c → c ≤ a → ∀ p : ℕ, (c-1)*10^16 ≤ p → p < c*10^16 →
    ∀ r : ℕ, r < 10^4 → ∀ e : ℕ, e ≤ 12 → (c = a → b ≤ e) →
      (e < 12 → p+1=c*10^16 ∧ r+e+1=10^4) → HeadTest p r c e T

theorem cover_of_heads {a b T : ℕ} (ha : a ≤ 16) (h : HeadCover a b T) : CoverFor a b T := by
  intro c hc hu p h1 h2 r hr e h3 h4 h5
  exact head_implies (mem_Ico.mpr ⟨hc,by omega⟩) (h c hc hu p h1 h2 r hr e h3 h4 h5)

def HeadCertificate : Prop :=
  InitialRange ∧ HeadCover 8 2 747 ∧ HeadCover 16 4 1017 ∧
  HeadCover 10 4 846 ∧ HeadCover 6 12 582 ∧ HeadCover 10 2 972

theorem head_suffices (cert : HeadCertificate) : Target := by
  obtain ⟨init,a,b,c,d,e⟩ := cert
  exact certificate_suffices ⟨init,cover_of_heads (by decide) a,cover_of_heads (by decide) b,
    cover_of_heads (by decide) c,cover_of_heads (by decide) d,cover_of_heads (by decide) e⟩

end RecordPacking.Short
