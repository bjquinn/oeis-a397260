import MatrixThree
import MatrixSkip
namespace RecordPacking.Matrix
open Finset OMA.S_oeis_a397260 Short Simd
set_option maxHeartbeats 2000000

def Line (c T p a : ℕ) : Prop :=
  ∀ m l : ℕ, 0<m → m<c*10^(a+9+l) → p=m/10^(l+9) → A m < T*9^(a+7+l)

def Per (c T p a s : ℕ) : Prop :=
  ∀ k : ℕ, k<10 → ∃ w : ℕ → ℕ, Safe (k*100+s) w ∧ (∀ i < 1000, w i ≤ 1024) ∧
    dot (gather p (B c*10^2-1)) (backwards w 1000) < enough c T (a+1) 2

theorem per_ok {c T p a s : ℕ} (v : ℕ → ℕ → ℕ)
    (hs : ∀ k : ℕ, k<10 → Safe (k*100+s) (v k) ∧ (∀ i < 1000, v k i ≤ 1024))
    (small : ∀ k ∈ range 10, dot (gather p (B c*10^2-1)) (backwards (v k) 1000)
        < enough c T (a+1) 2) : Per c T p a s := by
  intro k hk
  exact ⟨v k,(hs k hk).1,(hs k hk).2,small _ (mem_range.mpr hk)⟩

theorem line_ok {c T p a : ℕ} (hc : c ∈ Ico 2 17) (pos : 0<p) (hs : p<16000000)
    {L : List ℕ}
    (h : ∀ s ∈ range 100, read (failures (gather p (B c*10^2-1)) (enough c T a 2)) s = 0 ∨ s ∈ L)
    (late : ∀ s ∈ L, Per c T p a s) : Line c T p a := by
  intro m l hm hu hp
  rcases h (m%100) (mem_range.mpr (by omega)) with ok|ok
  · rw [show a+9+l = a+8+(l+1) by omega] at hu
    rw [show l+9 = l+1+8 by omega] at hp
    rw [show a+7+l = a+6+(l+1) by omega]
    exact lift hc hm hu hp pos hs (by decide : 2≤2) ok
  obtain ⟨w,f,b,d⟩ := late _ ok (m%1000/100) (by omega)
  rw [show m%1000/100*100+m%100=m%1000 by omega] at f
  exact lift3 (a:=a+1) hc hm hu hp pos hs (by decide : 2≤2) f b d

theorem row_ok {c T : ℕ} (hc : c ∈ Ico 2 17)
    (ok : ∀ i ∈ range 100, coarse c T ((c-1)*100+i) 2)
    (late : ∀ u ∈ Ico ((c-1)*1000) (c*1000), deferred u = true → Line c T u 3) :
    Band c T 12 := by
  intro m l hm lo hi
  let u := m/10^(l+9)
  let p := u/10
  have w (z : ℕ) : z*10^(12+l)=z*1000*10^(l+9) := by
    rw [show 12+l=3+(l+9) by omega,pow_add,← mul_assoc]; rfl
  have hl : (c-1)*1000 ≤ u := (Nat.le_div_iff_mul_le (by positivity : 0<10^(l+9))).mpr
    (by rwa [← w])
  have hh : u < c*1000 := (Nat.div_lt_iff_lt_mul (by positivity : 0<10^(l+9))).mpr
    (by rwa [← w])
  obtain ⟨a,b⟩ := mem_Ico.mp hc
  have hp : p=m/10^(9+(l+1)) := by
    unfold p u
    rw [show 9+(l+1)=l+9+1 by omega,pow_succ 10 (l+9),Nat.div_div_eq_div_mul]
  have l1 : (c-1)*100≤p := by unfold p; omega
  have l2 : p<c*100 := by unfold p; omega
  have v := ok (p-(c-1)*100) (mem_range.mpr (by omega))
  rw [Nat.add_sub_cancel' l1] at v
  rcases v with t|t
  · rw [show 12+l=2+8+(l+2) by omega] at hi
    rw [show 12-2+l=2+6+(l+2) by omega]
    rw [show 9+(l+1)=l+2+8 by omega] at hp
    exact test_true hc hm hi hp (by omega) (by omega) t
  have g := t (u%10) (mem_range.mpr (by omega))
  rw [show p*10+u%10=u by unfold p; omega] at g
  rcases g with g|g
  · exact late u (mem_Ico.mpr ⟨hl,hh⟩) g _ _ hm hi rfl
  rw [show 12+l=3+8+(l+1) by omega] at hi
  rw [show 12-2+l=3+6+(l+1) by omega]
  exact test_true hc hm hi (by rw [show l+1+8=l+9 by omega]) (by omega) (by omega) g

#print axioms line_ok
#print axioms row_ok
end RecordPacking.Matrix