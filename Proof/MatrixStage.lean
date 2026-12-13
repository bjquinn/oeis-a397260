import MatrixLate
import MatrixMore
namespace RecordPacking.Matrix
open Finset OMA.S_oeis_a397260 Short
set_option maxHeartbeats 3000000

theorem simple_line {c T p : ℕ} (hc : c ∈ Ico 2 17) (pos : 0<p)
    (hs : p<16000000) (x : test c T p 4) : Line c T p 4 := by
  intro m l hm hu hp
  rw [show 4+9+l=4+8+(l+1) by omega] at hu
  rw [show l+9=l+1+8 by omega] at hp
  rw [show 4+7+l=4+6+(l+1) by omega]
  exact test_true hc hm hu hp pos hs x

theorem more_ok {c T : ℕ} (hc : c ∈ Ico 2 17)
    (ok : ∀ i ∈ range 100, staged c T ((c-1)*100+i) 2)
    (late : ∀ u ∈ Ico ((c-1)*1000) (c*1000), reserved u = true → Line c T u 3 ∨ (∀ i ∈ range 10, Line c T (u*10+i) 4)) :
    Band c T 13 := by
  intro m l hm lo hi
  let u := m/10^(l+10)
  let p := u/10
  have w (z : ℕ) : z*10^(13+l)=z*1000*10^(l+10) := by
    rw [show 13+l=3+(l+10) by omega,pow_add,← mul_assoc]; rfl
  have hl : (c-1)*1000 ≤ u := (Nat.le_div_iff_mul_le (by positivity : 0<10^(l+10))).mpr
    (by rwa [← w])
  have hh : u < c*1000 := (Nat.div_lt_iff_lt_mul (by positivity : 0<10^(l+10))).mpr
    (by rwa [← w])
  obtain ⟨a,b⟩ := mem_Ico.mp hc
  have hp : p=m/10^(9+(l+2)) := by
    unfold p u
    rw [show 9+(l+2)=l+10+1 by omega,pow_succ 10 (l+10),Nat.div_div_eq_div_mul]
  have l1 : (c-1)*100≤p := by unfold p; omega
  have l2 : p<c*100 := by unfold p; omega
  have v := ok (p-(c-1)*100) (mem_range.mpr (by omega))
  rw [Nat.add_sub_cancel' l1] at v
  rcases v with t|t
  · rw [show 13+l=2+8+(l+3) by omega] at hi
    rw [show 13-2+l=2+6+(l+3) by omega]
    rw [show 9+(l+2)=l+3+8 by omega] at hp
    exact test_true hc hm hi hp (by omega) (by omega) t
  have g := t (u%10) (mem_range.mpr (by omega))
  rw [show p*10+u%10=u by unfold p; omega] at g
  rcases g with g|g
  · rcases late u (mem_Ico.mpr ⟨hl,hh⟩) g with v|v
    · rw [show 13+l=3+9+(l+1) by omega] at hi
      rw [show 13-2+l=3+7+(l+1) by omega]
      exact v m (l+1) hm hi (by rw [show l+1+9=l+10 by omega])
    let d := m/10^(l+9)
    have e : u=d/10 := by
      unfold d u
      rw [show l+10=l+9+1 by omega,pow_succ 10 (l+9),Nat.div_div_eq_div_mul]
    have r := v (d%10) (mem_range.mpr (by omega))
    rw [show u*10+d%10=d by omega] at r
    exact r m l hm hi rfl
  rw [show 13+l=3+8+(l+2) by omega] at hi
  rw [show 13-2+l=3+6+(l+2) by omega]
  exact test_true hc hm hi (by rw [show l+2+8=l+10 by omega]) (by omega) (by omega) g

#print axioms more_ok
end RecordPacking.Matrix