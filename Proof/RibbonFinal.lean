import RibbonTail
import FixedFinal
namespace RecordPacking.Short.Fixed.Closed
open Finset OMA.S_oeis_a397260

theorem extra_bound {m p r e l T : ℕ}
    (hm : 0 < m) (hp : p=m/10^(3+l)) (hr : r=m%10^3)
    (he : m+e < 10*10^(15+l)) (hs : 10^12 ≤ p)
    (exactly : e < 12 → m+e+1=10*10^(15+l))
    (test : Extra p r e T) :
    A m < T*9^(13+l) := by
  have h := cofactor_sum (Q:=10^7) hm
  have a := extra_head hp hr he hs exactly
  obtain ⟨ends,cmp⟩ := test
  have eq : r%100=m%100 := by
    rw [hr,Nat.mod_mod_of_dvd m (by decide : 100 ∣ 10^3)]
  rw [eq] at ends
  have b := Paired.sharp_tail (k:=15+l) hm (by omega) (by omega) ends
  have cost : Paired.price1000 r=Paired.price1000 m := by unfold Paired.price1000; rw [eq]
  rw [cost] at cmp
  have d := Nat.mul_lt_mul_of_pos_right cmp (by positivity : 0 < 9^l)
  rw [pow_add 9 15] at b
  rw [pow_add 9 13]
  linarith only [a,b,d,h]


def Comparisons : Prop :=
  Remaining 8 2 747 4 ∧ Remaining 16 4 1017 5 ∧ Remaining 10 4 846 5 ∧
  Remaining 6 12 582 3 ∧ Remaining 10 2 972 5

theorem high_clipped {a b T l m z : ℕ} (hb : b ≤ 12) (ha : a ≤ 16)
    (cover : Remaining a b T z) (hz : 1 ≤ z) (far : z*10^(15+l) ≤ m) (hm : 0 < m) (lt : m < a*10^(15+l)-b) :
    A m < T*9^(13+l) := by
  let p := m/10^(3+l)
  let r := m%10^3
  let c := p/10^12+1
  have hp : p=m/10^(3+l) := rfl
  have hr : r=m%10^3 := rfl
  have hl : 0 < 10^(3+l) := by positivity
  have hs : 10^12 ≤ p := by
    rw [hp,Nat.le_div_iff_mul_le hl,← pow_add, show 12+(3+l)=15+l by omega]
    exact (Nat.le_mul_of_pos_left _ hz).trans far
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
  have ht := cover.2 c zc ca p hpc hcp r (Nat.mod_lt _ (by decide)) e hcap eqC hn
  rcases ht with ht|⟨eq,ht⟩
  · have cert := head_implies (c:=c) (mem_Ico.mpr ⟨hc,by omega⟩) ht
    exact projected_bound hm (by omega) hp hr he hs cert
  have exactOff (small : e < 12) : m+e+1=c*10^(15+l) := by
    unfold e at small ⊢
    omega
  rw [eq] at exactOff he
  exact extra_bound hm hp hr he hs exactOff ht


theorem finished_band {a b T z : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 16)
    (hb : b ≤ 12) (ht : 582 ≤ T) (hz : 1 ≤ z)
    (early : ∀ m t : ℕ, 0 < m → m < z*10^(t+7) → A m < T*9^(t+5))
    (lower : ∀ t : ℕ, T*9^t ≤ A (a*10^(t+2)-b))
    (cert : Remaining a b T z) {k : ℕ} (hk : 6 ≤ k) :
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
  by_cases sm : k < 15
  · exact cert.1 k hk sm m (le_of_not_gt low) ml
  apply lt_of_lt_of_le _ cost
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt sm)
  rw [floorAt,if_neg (by omega : ¬ 15+l < 6),if_neg (by omega : ¬ 15+l = 6)] at low
  rw [show 15+l-2=13+l by omega]
  exact high_clipped hb ha' cert hz (le_of_not_gt low) hm ml

theorem comparisons_suffice (h : Comparisons) : Target := by
  obtain ⟨h8,h16,h4,h6,h2⟩ := h
  obtain ⟨s8,s16,s4,s6,s2⟩ := Strips.first_scales
  have weak (T : ℕ) (ht : 846 ≤ T) (m t : ℕ) (hm : 0 < m) (hi : m < 5*10^(t+7)) :
      A m < T*9^(t+5) := (five_range hm hi).trans_le (Nat.mul_le_mul_right _ ht)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro k
    by_cases h : k < 6
    · exact s8 k h
    refine finished_band (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ _ => four_range) ?_ h8 (by omega)
    intro t
    have z := lower_eight (t+1)
    rw [pow_succ 9 t] at z
    exact le_trans (by ring_nf; omega) z
  · intro k
    by_cases h : k < 6
    · exact s16 k h
    refine finished_band (by decide) (by decide) (by decide) (by decide) (by decide)
      (weak _ (by decide)) ?_ h16 (by omega)
    intro t
    have z := lower_sixteen (t+1)
    rw [pow_succ 9 t] at z
    exact le_trans (by ring_nf; omega) z
  · intro k hk
    by_cases h : k < 7
    · exact s4 k hk h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm 1 j,pow_succ']
    refine finished_band (by decide) (by decide) (by decide) (by decide) (by decide)
      (weak _ (by decide)) ?_ h4 (by omega)
    intro t
    have z := lower_four (t+1)
    rw [pow_succ' 10 (t+2),pow_succ 9 t] at z
    exact le_trans (by ring_nf; omega) z
  · intro k hk
    by_cases h : k < 6
    · exact s6 k hk h
    exact finished_band (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ _ => three_range) lower_six h6 (by omega)
  · intro k hk
    by_cases h : k < 7
    · exact s2 k (by omega) h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ k)
    rw [add_comm 1 j,pow_succ']
    refine finished_band (by decide) (by decide) (by decide) (by decide) (by decide)
      (weak _ (by decide)) ?_ h2 (by omega)
    intro t
    have z := lower_two (t+2)
    rw [pow_succ' 10 (t+2),pow_add 9 t 2] at z
    exact le_trans (by ring_nf; omega) z

#print axioms comparisons_suffice
end RecordPacking.Short.Fixed.Closed
