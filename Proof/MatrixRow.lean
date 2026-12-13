import MatrixLift
import Matrix13
namespace RecordPacking.Matrix
open Finset OMA.S_oeis_a397260 Short
set_option maxHeartbeats 1800000

def Band (c T K : ℕ) : Prop :=
  ∀ m l : ℕ, 0<m → (c-1)*10^(K+l)≤m → m<c*10^(K+l) → A m < T*9^(K-2+l)

theorem two_true {c T l m p : ℕ} (hc : c ∈ Ico 2 17)
    (hm : 0<m) (hu : m<c*10^(11+l)) (hp : p=m/10^(9+l))
    (pos : 0<p) (hs : p<1600) (ok : two c T p 2) :
    A m < T*9^(9+l) := by
  rcases ok with x|x
  · rw [show 9+l=l+1+8 by omega] at hp
    rw [show 11+l=2+8+(l+1) by omega] at hu
    rw [show 9+l=2+6+(l+1) by omega]
    exact test_true hc hm hu hp pos (by omega) x
  let u := m/10^(l+8)
  have e : p=u/10 := by
    rw [hp,show 9+l=l+8+1 by omega,pow_succ,← Nat.div_div_eq_div_mul]
  have y := x (u%10) (mem_range.mpr (by omega))
  rw [show p*10+u%10=u by omega] at y
  exact test_true hc hm (a:=3) (l:=l) hu (p:=u) rfl (by omega) (by omega) y

theorem from_two {c T : ℕ} (hc : c ∈ Ico 2 17)
    (ok : ∀ i ∈ range 100, two c T ((c-1)*100+i) 2) : Band c T 11 := by
  intro m l hm lo hi
  let p := m/10^(9+l)
  have w (z : ℕ) : z*10^(11+l)=z*100*10^(9+l) := by
    rw [show 11+l=2+(9+l) by omega,pow_add,← mul_assoc]; rfl
  have hl : (c-1)*100 ≤ p := (Nat.le_div_iff_mul_le (by positivity : 0<10^(9+l))).mpr
    (by rwa [← w])
  have hh : p < c*100 := (Nat.div_lt_iff_lt_mul (by positivity : 0<10^(9+l))).mpr
    (by rwa [← w])
  have a := (mem_Ico.mp hc).1
  have b := (mem_Ico.mp hc).2
  have v := ok (p-(c-1)*100) (mem_range.mpr (by omega))
  rw [Nat.add_sub_cancel' hl] at v
  exact two_true hc hm hi (p:=p) rfl (by omega) (by omega) v

theorem thirteen : Band 13 1017 11 := from_two (by decide) row13

#print axioms thirteen
end RecordPacking.Matrix