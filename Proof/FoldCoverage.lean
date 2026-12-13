import FoldPrice
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier OMA.S_oeis_a397260
set_option maxHeartbeats 2400000

def Clear (c p a : ℕ) : Prop :=
  ∀ m l : ℕ, 0<m → m<c*10^(15+l) → p=m/10^(15-a+l) →
  (m/10^(9+l),m%1000) ∉ exceptional → A m < standard c*9^(13+l)

theorem quick_clear {p a c : ℕ} (hc : c ∈ Ico 2 17)
    (ha : a≤6) (pos : 0<p) (hs : p<16000000) (h : simple p a c = true) :
    Clear c p a := by
  intro m l hm hu hp _
  let v := 7-a+l
  rw [show 15+l=a+8+v by unfold v; omega] at hu
  rw [show 15-a+l=v+8 by unfold v; omega] at hp
  rw [show 13+l=a+6+v by unfold v; omega]
  apply test_true hc hm hu hp pos hs
  unfold simple at h
  rw [signals_eq hs (by decide : 0≤2),signals_eq hs (by decide : 1≤2)] at h
  split at h
  next e => exact Or.inl e
  next => exact Or.inr (of_decide_eq_true h)

theorem narrow_clear {p a c : ℕ} (hc : c ∈ Ico 2 17)
    (ha : a≤6) (pos : 0<p) (hs : p<16000000) (h : narrow p a c) :
    Clear c p a := by
  intro m l hm hu hp out
  have z := h (m%100) (mem_range.mpr (by omega))
  rw [signals_eq hs (by decide : 2≤2)] at z
  rcases z with y|⟨code,t⟩
  · let v := 7-a+l
    rw [show 15+l=a+8+v by unfold v; omega] at hu
    rw [show 15-a+l=v+8 by unfold v; omega] at hp
    rw [show 13+l=a+6+v by unfold v; omega]
    exact lift hc hm hu hp pos hs (by decide : 2≤2) y
  let k := m%1000/100
  have hk : k<10 := by unfold k; omega
  have e : k*100+m%100=m%1000 := by unfold k; omega
  obtain ⟨w,b⟩ := digit_valid code hk
  rw [e] at w
  rcases t k (mem_range.mpr hk) with ⟨ea,em⟩|y
  · subst a
    rw [hp,e] at em
    exact False.elim (out em)
  let v := 6-a+l
  rw [show 15+l=a+1+8+v by unfold v; omega] at hu
  rw [show 15-a+l=v+9 by unfold v; omega] at hp
  rw [show 13+l=a+1+6+v by unfold v; omega]
  exact lift3 hc hm hu hp pos hs (by decide : 2≤2) w b y

theorem ten_clear {c p a : ℕ} (ha : a<6)
    (children : ∀ i ∈ range 10, Clear c (p*10+i) (a+1)) : Clear c p a := by
  intro m l hm hu hp out
  let v := m/10^(15-(a+1)+l)
  have e : p=v/10 := by
    unfold v
    rw [hp,show 15-a+l=15-(a+1)+l+1 by omega,pow_succ 10 (15-(a+1)+l),
      Nat.div_div_eq_div_mul]
  exact children (v%10) (mem_range.mpr (by omega)) _ _ hm hu (by change p*10+v%10=v; omega) out

theorem row_clear {c : ℕ}
    (ok : ∀ i ∈ range 100, Clear c ((c-1)*100+i) 2) : Link.Row c := by
  intro m l hm lo hi out
  let p := m/10^(13+l)
  have w (z : ℕ) : z*10^(15+l)=z*100*10^(13+l) := by
    rw [show 15+l=2+(13+l) by omega,pow_add,← mul_assoc]; rfl
  have hl : (c-1)*100 ≤ p := (Nat.le_div_iff_mul_le (by positivity : 0<10^(13+l))).mpr
    (by rwa [← w])
  have hh : p < c*100 := (Nat.div_lt_iff_lt_mul (by positivity : 0<10^(13+l))).mpr
    (by rwa [← w])
  have v := ok (p-(c-1)*100) (mem_range.mpr (by omega))
  rw [Nat.add_sub_cancel' hl] at v
  exact v m l hm hi rfl out

#print axioms quick_clear
#print axioms narrow_clear
#print axioms ten_clear
#print axioms row_clear
end RecordPacking.Matrix