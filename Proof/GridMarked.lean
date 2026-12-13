import GridMark
import GridMany
import GridLink
namespace RecordPacking.Grid
open Finset Strips Short OMA.S_oeis_a397260 Inner Short.Fixed.Frontier

theorem and_read {x y z m : ℕ} (he : x &&& y = z) (hz : coeff z m=0) :
    coeff x m &&& coeff y m = 0 := by
  have r := (congrArg (fun u => coeff u m) he).trans hz
  dsimp only [coeff] at r
  have ep : place m = 2^(26*m) := by rw [place,Nat.shiftLeft_eq,one_mul]
  rw [ep,Nat.and_div_two_pow] at r
  unfold base at r
  rw [Nat.and_mod_two_pow,← ep] at r
  exact r

theorem read_flag {p r t z : ℕ} (hr : r < 100)
    (flag : coeff z r = 0) (pass : markCheck p t z = true) : worth vec p r < t := by
  obtain ⟨_,safe,bits⟩ := of_decide_eq_true pass
  have ok (a : ℕ) (h : a < 100) := (table a (mem_range.mpr h)).1
  have small (a : ℕ) (h : a < 100) (i : ℕ) (hi : i < 100) :=
    (table a (mem_range.mpr h)).2.1 i (mem_range.mpr hi)
  let g := fun i => worth vec p i + (base/2-t)
  have hg (i : ℕ) (hi : i < 100) : g i < base := by
    have b : worth vec p i ≤ 81*bound p := by
      rw [worth,bound,total_eq,mul_sum]
      apply sum_le_sum
      intro q _
      rw [mul_comm 81]
      exact Nat.mul_le_mul_left _ (small _ (by omega) _ hi)
    exact lt_of_le_of_lt (Nat.add_le_add_right b _) safe
  rw [big_eq vec p ok,units,mul_sum,mul_sum,← sum_add_distrib] at bits
  simp only [← add_mul] at bits
  have e := and_read (m:=r) bits flag
  change (coeff (∑ i ∈ range 100, g i * place i) r &&&
      coeff (∑ i ∈ range 100, base/2 * place i) r)=0 at e
  rw [at_pos g _ _ hg hr,at_pos (fun _ => base/2) _ _ (fun _ _ => by decide) hr] at e
  have w := rejected (hg r hr) e
  unfold g at w
  omega


theorem worth_pass {m T c p h l t : ℕ} (hc : c ∈ Ico 2 11) (hm : 0 < m)
    (hk : m < c*10^(h+l+5)) (hp : 0 < p)
    (lo : p*10^(l+5) ≤ m) (hi : m < (p+1)*10^(l+5))
    (enough : 100*t + cap100 c * 125 * 9^(h+2) ≤ 100*T*9^(h+3))
    (b : worth vec p (m%100) < t) : A m < T * 9^(h+l+3) := by
  have h10 := (mem_Ico.mp hc).2
  obtain ⟨r,u,hcst⟩ := fifteen_rows c (mem_Ico.mpr ⟨(mem_Ico.mp hc).1,by omega⟩)
  have bb : B c = 1 := by rw [B,if_pos (by omega)]
  rw [bb] at u
  let s := m.divisors.filter (fun d => d*1000 ≤ m)
  have tail : 4*9^5 * (∑ d ∈ s, digProd d) ≤ (4*Short.top c+5*Short.full c)*5^0*9^(h+l+2) :=
    four_tail (l:=h+l+2) (j:=0) (B:=1) hm (by have := (mem_Ico.mp hc).1; omega)
      hk (by omega) r u s (fun d hd => (Nat.mem_divisors.mp (mem_filter.mp hd).1).1)
        (fun d hd => (mem_filter.mp hd).2)
  have head : (∑ q ∈ Ico 1 1000, via m q) ≤ worth vec p (m%100) * 9^l := by
    rw [worth,sum_mul]
    refine le_trans (sum_le_sum (fun _ hq => term_le hq hp lo hi)) ?_
    exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (le_refl _) (by decide))
      (fun _ _ _ => Nat.zero_le _)
  have a := (cofactor_sum (Q:=1000) hm).trans_lt
    (Nat.add_lt_add_right (head.trans_lt (Nat.mul_lt_mul_of_pos_right b (by positivity : 0 < 9^l)))
      (∑ d ∈ s, digProd d))
  have cmp := Nat.mul_le_mul_right (9^l) enough
  have cst := Nat.mul_le_mul_right (9^(h+2) * 9^l) hcst
  rw [show h+l+2=h+2+l by omega,pow_add 9 (h+2) l] at tail
  rw [show h+l+3=h+3+l by omega,pow_add 9 (h+3) l]
  linarith only [a,tail,cmp,cst]


theorem buy_low {c P r p t T : ℕ} (hc : c ∈ Ico 2 11)
    (hp : 0 < p) (small : p < 1000) (hP : P/10^5=p)
    (cost : 100*t + cap100 c * 125 * 9^3 ≤ 100*T*9^4)
    (h2 : worth vec p (r%100) < t) : Cheap P r c T := by
  have b := (mem_Ico.mp hc).2
  have bb : B c = 1 := by rw [B,if_pos (by omega)]
  have lim : (p+1)*10^6 ≤ 10^16 := by omega
  have wide : ∀ q ∈ Ico 1 1000, Wide p 6 (len 6) q := fun _ hq => (enough hp hq).1
  have size := bins_le (p:=p) (L:=6) (Q:=1000) (len 6) lim (by decide)
  rw [filter_eq_self.mpr wide] at size
  have h1 := priced (r:=r) hp size
  have h3 := (fifteen_rows c (mem_Ico.mpr ⟨(mem_Ico.mp hc).1,by omega⟩)).2.2
  refine ⟨1,by decide,6,by decide,0,by decide,4,by decide,by decide,by decide,?_⟩
  change P/10^(6-1)=p at hP
  rw [hP,bb]
  refine ⟨lim,by decide,wide,?_⟩
  change 4*9^5*charge (Ico 1 1000) (upper p 6 (len 6)) (weights r) +
    (4*Short.top c+5*Short.full c)*1*9^4 < 4*9^5*(T*9^5)
  linarith only [cost,h1,h2,h3]


theorem low_quotas : ∀ c ∈ Icc 4 10,
    100*lowLimit c + cap100 c*125*9^3 ≤ 100*target c*9^4 := by decide +kernel

theorem all_low {c : ℕ} (hc : c ∈ Icc 4 10) : block c := by
  rw [mem_Icc] at hc
  rcases (show c=4 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8 ∨ c=9 ∨ c=10 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10

#print axioms read_flag
#print axioms worth_pass
#print axioms buy_low
#print axioms all_low
end RecordPacking.Grid
