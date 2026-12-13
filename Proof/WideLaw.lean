import WideGrid

namespace RecordPacking.Uniform
open Finset Strips Short OMA.S_oeis_a397260 Inner Short.Fixed.Frontier
open Grid (vec table len_cases tailweight)

def lastBound (p q b : ℕ) :=
  let y := ((p+1)*b-1)/q
  let z := fast 6 y
  let v := y/10*10
  if p*b < v*q then max z (fast 6 (v-1)) else z

theorem lastBound_ok {p q b x : ℕ} (hq : 0 < q) (hb : b ≤ 10*q)
    (lo : p*b/q ≤ x) (hi : x ≤ ((p+1)*b-1)/q) :
    digProd x ≤ lastBound p q b := by
  let y := ((p+1)*b-1)/q
  have hxy : x ≤ y := hi
  have width : y ≤ x+10 := by
    have zl : p*b < (x+1)*q := (Nat.div_lt_iff_lt_mul hq).mp (by omega)
    have zu : y*q ≤ (p+1)*b-1 := Nat.div_mul_le_self _ _
    rw [add_mul,one_mul] at zl zu
    by_contra! hx
    have bad := Nat.mul_le_mul_right q (show x+11 ≤ y by omega)
    rw [add_mul] at bad
    omega
  change digProd x ≤ if p*b < y/10*10*q then max (fast 6 y) (fast 6 (y/10*10-1)) else fast 6 y
  by_cases he : x/10=y/10
  · have h := (same_tens hxy he).trans (fast_bound 6 y)
    split <;> omega
  have lt : p*b < y/10*10*q := (Nat.div_lt_iff_lt_mul hq).mp (by omega)
  rw [if_pos lt]
  exact le_max_of_le_right ((same_tens (b:=y/10*10-1) (a:=x) (by omega) (by omega)).trans (fast_bound 6 _))


theorem leading {m q p l : ℕ} (hq : q ∈ Ico 1 1000) (eq : q*(m/q)=m)
    (lo : p*10^(l+5) ≤ m) (hi : m < (p+1)*10^(l+5)) :
    digProd (m/q/100) ≤ headCost p q * 9^l := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp hq
  have b (b u : ℕ) (hs : b*10^u=10^(l+3)) (h : b ≤ 10*q) :
      digProd (m/q/100) ≤ lastBound p q b * 9^u := by
    have z := high_interval (q:=q) (p:=p) (b:=b) (u:=2+u) (d:=m/q) h1
      (by rw [eq,pow_add 10 2 u, mul_assoc, mul_left_comm b,hs,← pow_add,show 2+(l+3)=l+5 by omega]; exact lo)
      (by rw [eq,pow_add 10 2 u, mul_assoc, mul_left_comm b,hs,← pow_add,show 2+(l+3)=l+5 by omega]; exact hi)
    rw [pow_add 10 2 u,← Nat.div_div_eq_div_mul] at z
    exact (digProd_suffix_bound _ _).trans (Nat.mul_le_mul_right _ (lastBound_ok h1 h z.1 z.2))
  unfold headCost
  rw [if_neg (by omega : ¬ q ≥ 1000)]
  by_cases t : q < 10
  · simp only [if_pos t]
    have r := b 10 (l+2) (by rw [pow_succ' 10 (l+2)]) (by omega)
    rw [pow_add 9 l 2] at r
    change digProd (m/q/100) ≤ lastBound p q 10 * 81 * 9^l
    exact r.trans_eq (by ring)
  simp only [if_neg t]
  by_cases t' : q < 100
  · simp only [if_pos t']
    have r := b 100 (l+1) (by rw [show l+3=l+1+2 by omega, pow_add 10 (l+1)]; ring) (by omega)
    rw [pow_succ 9 l] at r
    change digProd (m/q/100) ≤ lastBound p q 100 * 9 * 9^l
    exact r.trans_eq (by ring)
  simp only [if_neg t',mul_one]
  exact b 1000 l (by rw [pow_add]; ring) (by omega)

theorem term_le {m q p l : ℕ} (hq : q ∈ Ico 1 1000) (hp : 0 < p)
    (lo : p*10^(l+5) ≤ m) (hi : m < (p+1)*10^(l+5)) :
    via m q ≤ headCost p q * coeff (vec (q%100)) (m%100) * 9^l := by
  unfold via
  split
  next hd =>
    have eq := Nat.mul_div_cancel' hd
    have low : 10^2 ≤ m/q := by
      have pow : 10^5 ≤ m := (Nat.pow_le_pow_right (by decide : 0<10) (by omega : 5 ≤ l+5)).trans
        ((Nat.le_mul_of_pos_left _ hp).trans lo)
      obtain ⟨a,b⟩ := mem_Ico.mp hq
      rw [Nat.le_div_iff_mul_le a]
      omega
    have hv := (table (q%100) (mem_range.mpr (by omega))).2.2 (m/q%100) (mem_range.mpr (by omega))
    rw [Nat.mod_mul_mod,Nat.mul_mod_mod,eq] at hv
    rw [chunk_spec 2 (m/q) low]
    exact (Nat.mul_le_mul (leading hq eq lo hi) hv).trans_eq (by ring)
  next => exact Nat.zero_le _


theorem enough {p q : ℕ} (hp : 0 < p) (hq : q ∈ Ico 1 1000) :
    Wide p 6 (len 6) q ∧ upper p 6 (len 6) q ≤ headCost p q := by
  have lo := (mem_Ico.mp hq).1
  have hi := (mem_Ico.mp hq).2
  have a : q ≤ 10^(len 6 q) ∧ 10^(len 6 q) ≤ 10*q ∧ len 6 q ≤ 3 := by
    rw [len_cases hq]
    split
    · omega
    split <;> omega
  refine ⟨⟨by omega,a.1.trans (Nat.le_mul_of_pos_left _ hp)⟩,?_⟩
  have b : lead p (len 6 q) q ≤ lastBound p q (10^(len 6 q)) := by
    unfold lead
    apply Finset.sup_le
    intro x hx
    exact lastBound_ok lo a.2.1 (mem_Icc.mp hx).1 (mem_Icc.mp hx).2
  refine (Nat.mul_le_mul_right (9^(6-len 6 q-3)) b).trans_eq ?_
  rw [len_cases hq,headCost,if_neg (by omega : ¬q ≥ 1000)]
  by_cases h : q<10
  · simp only [if_pos h]; rfl
  simp only [if_neg h]
  by_cases u : q<100
  · simp only [if_pos u]; rfl
  simp only [if_neg u]; rfl


theorem priced {p r : ℕ} (hp : 0 < p)
    (sz : ∀ i < 1000, bins (Ico 1 1000) (upper p 6 (len 6)) i ≤ 2^62) :
    charge (Ico 1 1000) (upper p 6 (len 6)) (weights r) ≤ bill p (r%100) * 9 := by
  rw [charge_eq sz (bounded r),bill,total_eq,sum_mul]
  have h : (∑ q ∈ Ico 1 1000, upper p 6 (len 6) q * weights r (q%1000)) ≤
      ∑ q ∈ Ico 1 1000, headCost p q * coeff (vec (q%100)) (r%100) * 9 := by
    apply sum_le_sum
    intro q hq
    exact (Nat.mul_le_mul (enough hp hq).2 (tailweight q r)).trans_eq (by ring)
  exact h.trans (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (le_refl _) (by decide))
    (fun _ _ _ => Nat.zero_le _))


theorem bill_pass {m T c p h l t : ℕ} (hc : c ∈ Ico 2 11) (hm : 0 < m)
    (hk : m < c*10^(h+l+5)) (hp : 0 < p)
    (lo : p*10^(l+5) ≤ m) (hi : m < (p+1)*10^(l+5))
    (enough : 100*t + cap100 c * 125 * 9^(h+2) ≤ 100*T*9^(h+3))
    (b : bill p (m%100) < t) : A m < T * 9^(h+l+3) := by
  have h10 := (mem_Ico.mp hc).2
  obtain ⟨r,u,hcst⟩ := fifteen_rows c (mem_Ico.mpr ⟨(mem_Ico.mp hc).1,by omega⟩)
  have bb : B c = 1 := by rw [B,if_pos (by omega)]
  rw [bb] at u
  let s := m.divisors.filter (fun d => d*1000 ≤ m)
  have tail : 4*9^5 * (∑ d ∈ s, digProd d) ≤ (4*Short.top c+5*Short.full c)*5^0*9^(h+l+2) :=
    four_tail (l:=h+l+2) (j:=0) (B:=1) hm (by have := (mem_Ico.mp hc).1; omega)
      hk (by omega) r u s (fun d hd => (Nat.mem_divisors.mp (mem_filter.mp hd).1).1)
        (fun d hd => (mem_filter.mp hd).2)
  have head : (∑ q ∈ Ico 1 1000, via m q) ≤ bill p (m%100) * 9^l := by
    rw [bill,total_eq,sum_mul]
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



#print axioms priced
#print axioms bill_pass
end RecordPacking.Uniform
