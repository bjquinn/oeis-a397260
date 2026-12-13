import RangeLaw
namespace RecordPacking.Short.Window
open Finset OMA.S_oeis_a397260

def cap (x y : ℕ) : ℕ :=
  if y < x then 0 else max (digProd y)
    ((range 17).sup fun t =>
      if 0 < t ∧ x < y/10^t*10^t then digProd (y/10^t*10^t-1) else 0)

theorem cap_ok {x y d : ℕ} (hx : 0 < x) (hl : x ≤ d) (hu : d ≤ y)
    (hy : y < 10^17) : digProd d ≤ cap x y := by
  unfold cap
  rw [if_neg (by omega)]
  apply interval_max hx hl hu (le_max_left _ _)
  intro t ht hty good
  have h17 : t < 17 := by
    by_contra! le
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 10) le).trans hty)) hy
  apply le_trans _ (le_max_right _ _)
  refine le_trans ?_ (le_sup (mem_range.mpr h17))
  rw [if_pos ⟨ht,good⟩]

def term (lo hi q : ℕ) := cap ((lo-1)/q+1) (hi/q)

theorem term_ok {lo hi m q : ℕ} (hl : 0 < lo) (hm : lo ≤ m) (hu : m ≤ hi)
    (cut : hi < 10^17) (hq : 0 < q) : via m q ≤ term lo hi q := by
  unfold via
  split
  next hd =>
    apply cap_ok (Nat.zero_lt_succ _) _ (Nat.div_le_div_right hu)
      ((Nat.div_le_self _ _).trans_lt cut)
    apply Nat.succ_le_of_lt
    rw [Nat.div_lt_iff_lt_mul hq,Nat.div_mul_cancel hd]
    omega
  next => exact Nat.zero_le _

theorem covers {lo hi c j t T R U : ℕ} (hc : c ∈ Ico 2 17)
    (hl : 0 < lo) (cut : hi < 10^17) (upper : hi < c*10^(t+j+3))
    (whole : FourRow c R (Ico 10 100))
    (first : FourRow c U ((Ico 10 100).filter (fun a => a*B c < 10*c)))
    (ok : 4*9^5 * (∑ q ∈ Ico 1 (B c*10^(j+3)), term lo hi q) +
      (4*U+5*R)*5^j*9^t < 4*9^5*T)
    {m : ℕ} (hm : lo ≤ m) (hu : m ≤ hi) : A m < T := by
  have pos := hl.trans_le hm
  have c0 := (mem_Ico.mp hc).1
  have c1 := (mem_Ico.mp hc).2
  let Q := B c*10^(j+3)
  have s := cofactor_sum (Q:=Q) pos
  have hs : ∑ q ∈ Ico 1 Q, via m q ≤ ∑ q ∈ Ico 1 Q, term lo hi q :=
    sum_le_sum (fun q h => term_ok hl hm hu cut (mem_Ico.mp h).1)
  have hb : c ≤ 10*B c := by unfold B; split <;> omega
  have tr := four_tail pos (by omega : 0<c) (hu.trans_lt upper) hb whole first
    (m.divisors.filter (fun d => d*Q ≤ m))
    (fun d h => (Nat.mem_divisors.mp (mem_filter.mp h).1).1)
    (fun d h => (mem_filter.mp h).2)
  unfold Q at s hs tr
  linarith only [s,hs,tr,ok]

theorem exhausted {lo hi Q T : ℕ}
    (hl : 0 < lo) (cut : hi < 10^17) (high : hi < Q)
    (ok : (∑ q ∈ Ico 1 Q, term lo hi q) < T)
    {m : ℕ} (hm : lo ≤ m) (hu : m ≤ hi) : A m < T := by
  have pos := hl.trans_le hm
  have s := cofactor_sum (Q:=Q) pos
  have empty : m.divisors.filter (fun d => d*Q ≤ m) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro d h
    have dp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp h).1).1 pos
    have a := Nat.le_mul_of_pos_left Q dp
    exact (not_lt_of_ge (a.trans (mem_filter.mp h).2)) (hu.trans_lt high)
  rw [empty,sum_empty,add_zero] at s
  exact s.trans_lt ((sum_le_sum (fun q h => term_ok hl hm hu cut (mem_Ico.mp h).1)).trans_lt ok)

theorem split_at {lo u hi T : ℕ}
    (left : ∀ n, lo ≤ n → n ≤ u → A n < T)
    (right : ∀ n, u+1 ≤ n → n ≤ hi → A n < T) :
    ∀ n, lo ≤ n → n ≤ hi → A n < T := by
  intro n l h
  by_cases b : n ≤ u
  · exact left n l b
  · exact right n (by omega) h

#print axioms covers
#print axioms exhausted
#print axioms split_at
end RecordPacking.Short.Window
