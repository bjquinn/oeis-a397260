import MatrixFive
import Ord6x4
import Ord8x5
import Ord9x2
import Ord10x13
namespace RecordPacking.Short.Fixed.Frontier.Link
open Finset OMA.S_oeis_a397260 RecordPacking.Matrix

theorem below_sixteen (c : ℕ) (hc : c ∈ Icc 4 15) : Row c := by
  obtain ⟨l,r⟩ := mem_Icc.mp hc
  have z : c=4 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8 ∨ c=9 ∨ c=10 ∨ c=11 ∨ c=12 ∨ c=13 ∨ c=14 ∨ c=15 := by omega
  rcases z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact of_low (by decide) all_four
  · exact of_low (by decide) all_five
  · exact ordinary6
  · exact of_band band7 (by decide) (by decide)
  · exact ordinary8
  · exact ordinary9
  · exact ordinary10
  · exact of_low (by decide) all_eleven
  · exact of_band band12 (by decide) (by decide)
  · exact of_band thirteen (by decide) (by decide)
  · exact of_band band14 (by decide) (by decide)
  · exact of_band band15 (by decide) (by decide)

theorem scoped_high {a b T l m z : ℕ} (ha : a ≤ 16) (hb : b ≤ 12) (hz : 3 ≤ z)
    (bulk : ∀ c ∈ Icc 4 a, Row c) (ends : Endpoints) (safe : Safe a b T)
    (far : z*10^(15+l) ≤ m) (hm : 0 < m) (lt : m < a*10^(15+l)-b) :
    A m < T*9^(13+l) := by
  let p := m/10^(3+l)
  let r := m%10^3
  let c := p/10^12+1
  have hp : p=m/10^(3+l) := rfl
  have hr : r=m%10^3 := rfl
  have hl : 0 < 10^(3+l) := by positivity
  have hs : 10^12 ≤ p := by
    rw [hp,Nat.le_div_iff_mul_le hl,← pow_add, show 12+(3+l)=15+l by omega]
    exact (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ z)).trans far
  have hc : 2 ≤ c := by unfold c; omega
  have hpc : (c-1)*10^12 ≤ p := by unfold c; omega
  have hcp : p < c*10^12 := by unfold c; omega
  have hmul (x : ℕ) : x*10^(15+l)=x*10^12*10^(3+l) := by ring
  have um : m < c*10^(15+l) := by
    rw [hmul,← Nat.div_lt_iff_lt_mul hl]
    exact hcp
  have ca : c ≤ a := by
    have u : p < a*10^12 := by
      rw [hp,Nat.div_lt_iff_lt_mul hl, ← hmul]
      omega
    unfold c; omega
  let e := min 12 (c*10^(15+l)-m-1)
  have he : m+e < c*10^(15+l) := by unfold e; omega
  have hcap : e ≤ 12 := min_le_left _ _
  have eqC : c = a → b ≤ e := by
    intro u
    unfold e
    rw [u]
    omega
  have hn (h : e < 12) : p+1=c*10^12 ∧ r+e+1=10^3 := by
    apply near hp hr _ h
    unfold e at h ⊢
    omega
  have zc : z < c := Nat.lt_of_mul_lt_mul_right (far.trans_lt um)
  have cz := mem_Icc.mpr (show 4 ≤ c ∧ c ≤ 16 by omega)
  have r0 : r < 1000 := Nat.mod_lt _ (by decide)
  have top_bound := safe c (mem_Icc.mpr ⟨by omega,ca⟩)
  by_cases ordinary : (p/10^6,r) ∉ exceptional
  · have hh : p/10^6=m/10^(9+l) := by
      rw [hp,Nat.div_div_eq_div_mul,← pow_add,show 3+l+6=9+l by omega]
    have lower : (c-1)*10^(15+l) ≤ m := by
      rw [hmul,← Nat.le_div_iff_mul_le hl]
      exact hpc
    have miss := ordinary
    rw [hh,hr] at miss
    exact (bulk c (mem_Icc.mpr ⟨(mem_Icc.mp cz).1,ca⟩) m l hm lower um miss).trans_le (Nat.mul_le_mul_right _ top_bound.1)
  have test : ∃ t ≤ T, tested p r c e t := by
    have source := ends c cz p (mem_Ico.mpr ⟨hpc,hcp⟩) r r0 (not_not.mp ordinary)
    by_cases u : excluded c ≤ e
    · exact ⟨_,top_bound.1,normal source u⟩
    have small : e < excluded c := by omega
    have ex := (size c).1
    obtain ⟨ca',cost⟩ := top_bound.2 e (mem_range.mpr small) eqC
    have mem := offsets.2.2 c (mem_Icc.mpr ⟨by omega,ca'⟩) e (mem_range.mpr small)
    obtain ⟨u1,u2⟩ := hn (by omega)
    exact ⟨_,cost,edge source u1 u2 mem⟩
  obtain ⟨t,ht,cert⟩ := test
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right (9^(13+l)) ht)
  rcases cert with ht'|⟨eq,ht'⟩
  · have good := head_implies (c:=c) (mem_Ico.mpr ⟨hc,by omega⟩) ht'
    exact projected_bound hm (by omega) hp hr he hs good
  have exactOff (small : e < 12) : m+e+1=c*10^(15+l) := by
    unfold e at small ⊢
    omega
  rw [eq] at exactOff he
  exact Closed.extra_bound hm hp hr he hs exactOff ht'

theorem above {a b T z k : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 16)
    (hb : b ≤ 12) (hz : 3 ≤ z)
    (early : ∀ m t : ℕ, 0 < m → m < z*10^(t+7) → A m < T*9^(t+5))
    (lower : ∀ t : ℕ, T*9^t ≤ A (a*10^(t+2)-b))
    (safe : Safe a b T) (bulk : ∀ c ∈ Icc 4 a, Row c) (hk : 15 ≤ k) :
    IsRecord (a*10^k-b) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  have pos := (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 15 ≤ 15+l)).trans
    (Nat.le_mul_of_pos_left _ ha)
  refine ⟨by omega,?_⟩
  intro m hm ml
  have cost := lower (13+l)
  rw [show 13+l+2=15+l by omega] at cost
  apply lt_of_lt_of_le _ cost
  by_cases h : m < z*10^(15+l)
  · rw [show 15+l=8+l+7 by omega] at h
    rw [show 13+l=8+l+5 by omega]
    exact early m _ hm h
  exact scoped_high ha' hb hz bulk (all_cells all_payments) safe (le_of_not_gt h) hm ml

theorem lower_rows {a : ℕ} (h : a≤15) (c : ℕ) (hc : c ∈ Icc 4 a) : Row c :=
  below_sixteen c (mem_Icc.mpr ⟨(mem_Icc.mp hc).1,(mem_Icc.mp hc).2.trans h⟩)

theorem far_four :
    (∀ k : ℕ, 15 ≤ k → IsRecord (8 * 10 ^ k - 2)) ∧
    (∀ k : ℕ, 16 ≤ k → IsRecord (10 ^ k - 4)) ∧
    (∀ k : ℕ, 15 ≤ k → IsRecord (6 * 10 ^ k - 12)) ∧
    (∀ k : ℕ, 16 ≤ k → IsRecord (10 ^ k - 2)) := by
  obtain ⟨t8,_,t4,t6,t2⟩ := prices
  have weak (T : ℕ) (ht : 846 ≤ T) (m t : ℕ) (hm : 0 < m) (hi : m < 5*10^(t+7)) :
      A m < T*9^(t+5) := (five_range hm hi).trans_le (Nat.mul_le_mul_right _ ht)
  refine ⟨?_,?_,?_,?_⟩
  · intro k hk
    refine above (by decide) (by decide) (by decide) (by decide)
      (fun _ _ => four_range) ?_ t8 (lower_rows (by decide)) hk
    intro t
    have z := lower_eight (t+1)
    rw [pow_succ 9 t] at z
    exact le_trans (by ring_nf; omega) z
  · intro k hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ k)
    rw [add_comm 1 j,pow_succ']
    refine above (by decide) (by decide) (by decide) (by decide)
      (weak _ (by decide)) ?_ t4 (lower_rows (by decide)) (by omega)
    intro t
    have z := lower_four (t+1)
    rw [pow_succ' 10 (t+2),pow_succ 9 t] at z
    exact le_trans (by ring_nf; omega) z
  · intro k hk
    exact above (by decide) (by decide) (by decide) (by decide)
      (fun _ _ => three_range) lower_six t6 (lower_rows (by decide)) hk
  · intro k hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ k)
    rw [add_comm 1 j,pow_succ']
    refine above (by decide) (by decide) (by decide) (by decide)
      (weak _ (by decide)) ?_ t2 (lower_rows (by decide)) (by omega)
    intro t
    have z := lower_two (t+2)
    rw [pow_succ' 10 (t+2),pow_add 9 t 2] at z
    exact le_trans (by ring_nf; omega) z

#print axioms far_four
end RecordPacking.Short.Fixed.Frontier.Link