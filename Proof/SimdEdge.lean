import SimdRoot
namespace RecordPacking.Simd
open Window Short Short.Fixed.Frontier Short.Fixed.Frontier.Link OMA.S_oeis_a397260 Finset Strips

def highest (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => max (f n) (highest f n)

theorem high_ok (f : ℕ → ℕ) {y n : ℕ} (h : y<n) : f y ≤ highest f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [highest]
    by_cases a : y=n
    · subst y; exact le_max_left _ _
    · exact le_max_of_le_right (ih (by omega))

def fine (q x c r e y : ℕ) :=
  if q*y%1000=r then
    (if q*(x+1)=c*10^12 ∧ q*(1000-y) ≤ e then 8 else 9) * chunk 3 y
  else 0

def finalTerm (P r c e : ℕ) (g : ℕ → ℕ) (q : ℕ) :=
  let x := ((P+1)*1000000-1)/q
  max (9*peak 7 (P*1000000/q) (x-1)*g (q%1000))
    (fast 13 x * highest (fine q x c r e) 1000)

def edged (P r c e : ℕ) (g : ℕ → ℕ) (q : ℕ) :=
  if q<1000 then
    if q≤12 then finalTerm P r c e g q else fullTerm P g q
  else 0

theorem edge_term {P r c e q : ℕ} {g : ℕ → ℕ}
    (hs : Safe r g) (same : ∀ p ∈ window P, e≤skip p r c) :
    rate P r c q ≤ finalTerm P r c e g q := by
  let x := ((P+1)*1000000-1)/q
  unfold rate
  apply Finset.sup_le
  intro p hp
  obtain ⟨l,u⟩ := mem_Ico.mp hp
  have px : p/q ≤ x := Nat.div_le_div_right (by omega)
  unfold Short.Fixed.allowance
  apply Finset.sup_le
  intro y hy
  split
  next eq =>
    rcases px.eq_or_lt with hx|hx
    · refine le_max_of_le_right ?_
      rw [hx,mul_comm _ (digProd x),mul_assoc]
      apply Nat.mul_le_mul (fast_bound _ x)
      refine le_trans ?_ (high_ok (fine q x c r e) (mem_range.mp hy))
      rw [fine,show (10:ℕ)^3=1000 by decide,if_pos (show q*y%1000=r from eq)]
      apply Nat.mul_le_mul_right
      have h := same p hp
      split_ifs <;> omega
    · refine le_max_of_le_left ?_
      have b : digProd (p/q) ≤ peak 7 (P*1000000/q) (x-1) := peak_ok 7 (Nat.div_le_div_right l)
        (Nat.le_sub_one_of_lt hx)
      have ub : (if q*(p/q+1)=c*10^12 ∧ q*(10^3-y) ≤ skip p r c then 8 else 9) ≤ (9:ℕ) := by
        split <;> decide
      exact Nat.mul_le_mul (Nat.mul_le_mul ub b) (hs q y (mem_range.mp hy) eq)
  next => exact Nat.zero_le _

theorem edged_le {P r c e : ℕ} {g : ℕ → ℕ} (hs : Safe r g)
    (same : ∀ p ∈ window P, e≤skip p r c) :
    (∑ q ∈ Ico 1 1000, rate P r c q) ≤ total (edged P r c e g) 1 10 := by
  rw [total_eq]
  have b (q : ℕ) (hq : q ∈ Ico 1 1000) : rate P r c q ≤ edged P r c e g q := by
    rw [edged,if_pos (mem_Ico.mp hq).2]
    split
    · exact edge_term hs same
    have h : rate P r c q ≤ 9*peak 7 (P*1000000/q) (((P+1)*1000000-1)/q)*g (q%1000) :=
      spend_weight hs (fun p hp => peak_ok 7 (Nat.div_le_div_right (mem_Ico.mp hp).1)
        (Nat.div_le_div_right (Nat.le_sub_one_of_lt (mem_Ico.mp hp).2)))
    apply h.trans
    dsimp only [fullTerm]
    split
    next cond => rw [cond,mul_zero]
    next => exact le_rfl
  exact (sum_le_sum b).trans (sum_le_sum_of_subset_of_nonneg
    (Ico_subset_Ico (le_refl _) (by decide)) (fun _ _ _ => Nat.zero_le _))

theorem paid_edge {P r c b j v u e : ℕ} {g : ℕ → ℕ}
    (target : ∀ p ∈ window P, goal p r c = standard c)
    (same : ∀ p ∈ window P, e≤skip p r c) (hs : Safe r g) (hb : b*1000=B c*10^(j+3)) (hj : j≤4)
    (h1 : total (edged P r c e g) 1 10=u) (h2 : Paid P g 1 b v)
    (ok : 100*(u+9*v+(1017-standard c)*9^14)+cap100 c*5^(j+3)*9^(13-j) < 100*(1017*9^14)) :
    Payment P r c := by
  have a := (edged_le (P:=P) (c:=c) hs same).trans_eq h1
  have d := h2.2 (rate P r c) (safe_rate hs)
  have hn : 1000 ≤ b*1000 := Nat.le_mul_of_pos_left _ h2.1
  have s := Nat.add_le_add a d
  rw [show 1*1000=1000 by decide, sum_Ico_consecutive _ (by decide : 1≤1000) hn] at s
  have x := join_any target hb.symm (by omega) s
  refine Or.inl ⟨j,hj,?_⟩
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 100 x) _).trans_lt ok

#print axioms paid_edge
end RecordPacking.Simd
