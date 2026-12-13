import Band7
import Band12
namespace RecordPacking.Short.Fixed.Frontier.Link
open Finset OMA.S_oeis_a397260 RecordPacking.Matrix
def Row (c : ℕ) : Prop :=
  ∀ m l : ℕ, 0<m → (c-1)*10^(15+l)≤m → m<c*10^(15+l) →
  (m/10^(9+l),m%1000) ∉ exceptional → A m < standard c*9^(13+l)

theorem of_band {c K : ℕ} (h : Band c (standard c) K) (hk : 2≤K) (u : K≤15) : Row c := by
  intro m l hm lo hi _
  have z := h m (15-K+l) hm
  rw [show K+(15-K+l)=15+l by omega,show K-2+(15-K+l)=13+l by omega] at z
  exact z lo hi

theorem of_low {c : ℕ} (hc : c ∈ Ico 2 17)
    (low : ∀ P r, (c-1)*10^6≤P → P<c*10^6 → Cheap P r c (standard c)) : Row c := by
  intro m l hm lo hi _
  have pos : 0 < (10:ℕ)^(9+l) := by positivity
  rw [show 15+l=6+(9+l) by omega,pow_add,← mul_assoc] at lo
  refine cheap_ok hc hm hi rfl rfl (low _ _ ((Nat.le_div_iff_mul_le pos).mpr lo) ?_)
  rw [Nat.div_lt_iff_lt_mul pos,mul_assoc,← pow_add,show 6+(9+l)=15+l by omega]
  exact hi

def SevenRows : Prop := ∀ c ∈ [6,8,9,10,14,15,16], Row c

theorem rows_done (rows : SevenRows) : ∀ c ∈ Icc 4 16, Row c := by
  intro c hc
  have := mem_Icc.mp hc
  by_cases h : c ∈ [6,8,9,10,14,15,16]
  · exact rows c h
  simp at h
  have z : c=4 ∨ c=5 ∨ c=7 ∨ c=11 ∨ c=12 ∨ c=13 := by omega
  rcases z with rfl|rfl|rfl|rfl|rfl|rfl
  · exact of_low (by decide) all_four
  · exact of_low (by decide) all_five
  · exact of_band band7 (by decide) (by decide)
  · exact of_low (by decide) all_eleven
  · exact of_band band12 (by decide) (by decide)
  · exact of_band thirteen (by decide) (by decide)

theorem row_high {a b T l m z : ℕ} (ha : a ≤ 16) (hb : b ≤ 12) (hz : 3 ≤ z)
    (bulk : ∀ c ∈ Icc 4 16, Row c) (ends : Endpoints) (safe : Safe a b T)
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
    exact (bulk c cz m l hm lower um miss).trans_le (Nat.mul_le_mul_right _ top_bound.1)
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

theorem row_finish {a b T z : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 16)
    (hb : b ≤ 12) (ht : 582 ≤ T) (hz : 3 ≤ z)
    (early : ∀ m t : ℕ, 0 < m → m < z*10^(t+7) → A m < T*9^(t+5))
    (lower : ∀ t : ℕ, T*9^t ≤ A (a*10^(t+2)-b))
    (cert : FiniteBand a b T z) (safe : Safe a b T) (bulk : ∀ c ∈ Icc 4 16, Row c) (ends : Endpoints) {k : ℕ} (hk : 6 ≤ k) :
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
  exact row_high ha' hb hz bulk ends safe (le_of_not_gt low) hm ml

theorem row_suffices (small : Small) (bulk : ∀ c ∈ Icc 4 16, Row c) (ends : Endpoints) : Target := by
  obtain ⟨h8,h16,h4,h6,h2⟩ := small
  obtain ⟨t8,t16,t4,t6,t2⟩ := prices
  obtain ⟨s8,s16,s4,s6,s2⟩ := Strips.first_scales
  have weak (T : ℕ) (ht : 846 ≤ T) (m t : ℕ) (hm : 0 < m) (hi : m < 5*10^(t+7)) :
      A m < T*9^(t+5) := (five_range hm hi).trans_le (Nat.mul_le_mul_right _ ht)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro k
    by_cases h : k < 6
    · exact s8 k h
    refine row_finish (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ _ => four_range) ?_ h8 t8 bulk ends (by omega)
    intro t
    have z := lower_eight (t+1)
    rw [pow_succ 9 t] at z
    exact le_trans (by ring_nf; omega) z
  · intro k
    by_cases h : k < 6
    · exact s16 k h
    refine row_finish (by decide) (by decide) (by decide) (by decide) (by decide)
      (weak _ (by decide)) ?_ h16 t16 bulk ends (by omega)
    intro t
    have z := lower_sixteen (t+1)
    rw [pow_succ 9 t] at z
    exact le_trans (by ring_nf; omega) z
  · intro k hk
    by_cases h : k < 7
    · exact s4 k hk h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm 1 j,pow_succ']
    refine row_finish (by decide) (by decide) (by decide) (by decide) (by decide)
      (weak _ (by decide)) ?_ h4 t4 bulk ends (by omega)
    intro t
    have z := lower_four (t+1)
    rw [pow_succ' 10 (t+2),pow_succ 9 t] at z
    exact le_trans (by ring_nf; omega) z
  · intro k hk
    by_cases h : k < 6
    · exact s6 k hk h
    exact row_finish (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ _ => three_range) lower_six h6 t6 bulk ends (by omega)
  · intro k hk
    by_cases h : k < 7
    · exact s2 k (by omega) h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ k)
    rw [add_comm 1 j,pow_succ']
    refine row_finish (by decide) (by decide) (by decide) (by decide) (by decide)
      (weak _ (by decide)) ?_ h2 t2 bulk ends (by omega)
    intro t
    have z := lower_two (t+2)
    rw [pow_succ' 10 (t+2),pow_add 9 t 2] at z
    exact le_trans (by ring_nf; omega) z


theorem seven_left (scores : EightOn) (rows : SevenRows) : Target := by
  obtain ⟨a,b,c,f,g⟩ := accounts (restore_six (restore_seven scores))
  exact row_suffices ⟨regain a,regain b,regain c,regain f,regain g⟩
    (rows_done rows) (all_cells all_payments)
#print axioms seven_left
end RecordPacking.Short.Fixed.Frontier.Link
