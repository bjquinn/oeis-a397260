import Frontier
namespace RecordPacking.Short.Fixed.Frontier
open Finset OMA.S_oeis_a397260

def tested (p r c e T : ℕ) := HeadTest p r c e T ∨ (c=10 ∧ Extra p r e T)

def Bulk : Prop :=
  ∀ c ∈ Icc 4 16, ∀ P ∈ Ico ((c-1)*10^6) (c*10^6), ∀ r < 1000,
    (P,r) ∉ exceptional → Cheap P r c (standard c)

def Deep : Prop :=
  ∀ c ∈ Icc 4 16, ∀ p ∈ Ico ((c-1)*10^12) (c*10^12), ∀ r < 1000,
    (p/10^6,r) ∈ exceptional → ∀ e ∈ Icc (excluded c) 12, tested p r c e (standard c)

def Edges : Prop :=
  ∀ v ∈ boundary, tested (v.1*10^12-1) (999-v.2.1) v.1 v.2.1 v.2.2

def Safe (a b T : ℕ) := ∀ c ∈ Icc 4 a, standard c ≤ T ∧
  ∀ e ∈ range (excluded c), (c=a → b ≤ e) → c ≤ 15 ∧ nextCost c e ≤ T

theorem prices : Safe 8 2 747 ∧ Safe 16 4 1017 ∧ Safe 10 4 846 ∧ Safe 6 12 582 ∧ Safe 10 2 972 := by
  unfold Safe
  decide +kernel

theorem high {a b T l m z : ℕ} (ha : a ≤ 16) (hb : b ≤ 12) (hz : 3 ≤ z)
    (bulk : Bulk) (deep : Deep) (edge : Edges) (safe : Safe a b T)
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
  by_cases ordinary : (p/10^6,r) ∉ exceptional ∧ excluded c ≤ e
  · have hh : p/10^6=m/10^(9+l) := by
      rw [hp,Nat.div_div_eq_div_mul,← pow_add,show 3+l+6=9+l by omega]
    have rng : p/10^6 ∈ Ico ((c-1)*10^6) (c*10^6) := by rw [mem_Ico]; omega
    have low := bulk c cz _ rng r r0 ordinary.1
    exact (cheap_ok (mem_Ico.mpr ⟨hc,by omega⟩) hm um hh hr low).trans_le
      (Nat.mul_le_mul_right _ top_bound.1)
  have test : ∃ t ≤ T, tested p r c e t := by
    by_cases u : excluded c ≤ e
    · have mem : (p/10^6,r) ∈ exceptional := by
        by_contra absent
        exact ordinary ⟨absent,u⟩
      exact ⟨_,top_bound.1,deep c cz p (mem_Ico.mpr ⟨hpc,hcp⟩) r r0 mem e (mem_Icc.mpr ⟨u,hcap⟩)⟩
    have small : e < excluded c := by omega
    have ex : excluded c ≤ 12 := by unfold excluded; split <;> first | decide | (split <;> first | decide | (split <;> decide))
    obtain ⟨ca',cost⟩ := top_bound.2 e (mem_range.mpr small) eqC
    have mem := offsets.2.2 c (mem_Icc.mpr ⟨by omega,ca'⟩) e (mem_range.mpr small)
    have v := edge _ mem
    obtain ⟨u1,u2⟩ := hn (by omega)
    refine ⟨_,cost,?_⟩
    change tested (c*10^12-1) (999-e) c e (nextCost c e) at v
    rwa [show c*10^12-1=p by omega,show 999-e=r by omega] at v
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

#print axioms prices
#print axioms high
end RecordPacking.Short.Fixed.Frontier
