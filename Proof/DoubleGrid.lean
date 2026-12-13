import GridMarked
namespace RecordPacking.DoubleGrid
open Finset Strips Short OMA.S_oeis_a397260 Inner Short.Fixed.Frontier
open RecordPacking.Grid (vec table unfold_num and_read)

def high (p q : ℕ) : ℕ :=
  if q ≥ 2000 then 0 else
  let b := if q < 10 then 10 else if q < 100 then 100 else 1000
  let y := ((p+1)*b-1)/q
  let z := fast 4 y
  let v := y/10*10
  let w := if p*b < v*q then max z (fast 4 (v-1)) else z
  w * (if q < 10 then 81 else if q < 100 then 9 else 1)

def big (f : ℕ → ℕ) (p : ℕ) := total (fun q => high p q * f (q%100)) 1 11
def bound (p : ℕ) := total (high p) 1 11

def worth (f : ℕ → ℕ) (p r : ℕ) :=
  ∑ q ∈ Ico 1 2049, high p q * coeff (f (q%100)) r

theorem big_eq (f : ℕ → ℕ) (p : ℕ) (ok : ∀ a < 100, f a < place 100) :
    big f p = ∑ r ∈ range 100, worth f p r * place r := by
  rw [big,total_eq]
  simp only [worth, sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [← mul_sum]
  have u := unfold_num (f (q%100)) 100
  rw [Nat.div_eq_of_lt (ok _ (by omega)),zero_mul,add_zero] at u
  rw [u]

def markCheck (p t z : ℕ) : Bool :=
  decide (t ≤ base/2 ∧ 81*bound p + (base/2-t) < base ∧
    ((big vec p+(base/2-t)*repunit 100) &&& (base/2*repunit 100)) = z)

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


theorem leading {m q p l : ℕ} (hq : q ∈ Ico 1 2000) (eq : q*(m/q)=m)
    (lo : p*10^(l+5) ≤ m) (hi : m < (p+1)*10^(l+5)) :
    digProd (m/q/100) ≤ high p q * 9^l := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp hq
  have b (b u : ℕ) (hs : b*10^u=10^(l+3)) (h : b ≤ 10*q) :
      digProd (m/q/100) ≤ endpoint p q b * 9^u := by
    have z := high_interval (q:=q) (p:=p) (b:=b) (u:=2+u) (d:=m/q) h1
      (by rw [eq,pow_add 10 2 u, mul_assoc, mul_left_comm b,hs,← pow_add,show 2+(l+3)=l+5 by omega]; exact lo)
      (by rw [eq,pow_add 10 2 u, mul_assoc, mul_left_comm b,hs,← pow_add,show 2+(l+3)=l+5 by omega]; exact hi)
    rw [pow_add 10 2 u,← Nat.div_div_eq_div_mul] at z
    exact (digProd_suffix_bound _ _).trans (Nat.mul_le_mul_right _ (endpoint_bound h1 h z.1 z.2))
  unfold high
  rw [if_neg (by omega : ¬ q ≥ 2000)]
  by_cases t : q < 10
  · simp only [if_pos t]
    have r := b 10 (l+2) (by rw [pow_succ' 10 (l+2)]) (by omega)
    rw [pow_add 9 l 2] at r
    change digProd (m/q/100) ≤ endpoint p q 10 * 81 * 9^l
    exact r.trans_eq (by ring)
  simp only [if_neg t]
  by_cases t' : q < 100
  · simp only [if_pos t']
    have r := b 100 (l+1) (by rw [show l+3=l+1+2 by omega, pow_add 10 (l+1)]; ring) (by omega)
    rw [pow_succ 9 l] at r
    change digProd (m/q/100) ≤ endpoint p q 100 * 9 * 9^l
    exact r.trans_eq (by ring)
  simp only [if_neg t',mul_one]
  exact b 1000 l (by rw [pow_add]; ring) (by omega)

theorem term_le {m q p l : ℕ} (hq : q ∈ Ico 1 2000) (hp : 2 ≤ p)
    (lo : p*10^(l+5) ≤ m) (hi : m < (p+1)*10^(l+5)) :
    via m q ≤ high p q * coeff (vec (q%100)) (m%100) * 9^l := by
  unfold via
  split
  next hd =>
    have eq := Nat.mul_div_cancel' hd
    have low : 10^2 ≤ m/q := by
      have pow : 2*10^5 ≤ m := (Nat.mul_le_mul hp
        (Nat.pow_le_pow_right (by decide : 0<10) (by omega : 5 ≤ l+5))).trans lo
      obtain ⟨a,b⟩ := mem_Ico.mp hq
      rw [Nat.le_div_iff_mul_le a]
      omega
    have hv := (table (q%100) (mem_range.mpr (by omega))).2.2 (m/q%100) (mem_range.mpr (by omega))
    rw [Nat.mod_mul_mod,Nat.mul_mod_mod,eq] at hv
    rw [chunk_spec 2 (m/q) low]
    exact (Nat.mul_le_mul (leading hq eq lo hi) hv).trans_eq (by ring)
  next => exact Nat.zero_le _

theorem worth_pass {m T c p h l t : ℕ} (hc : c ∈ Ico 11 17) (hm : 0 < m)
    (hk : m < c*10^(h+l+5)) (hp : 2 ≤ p)
    (lo : p*10^(l+5) ≤ m) (hi : m < (p+1)*10^(l+5))
    (enough : 100*t + cap100 c * 125 * 9^(h+2) ≤ 100*T*9^(h+3))
    (b : worth vec p (m%100) < t) : A m < T * 9^(h+l+3) := by
  have h10 := (mem_Ico.mp hc).1
  have h17 := (mem_Ico.mp hc).2
  obtain ⟨r,u,hcst⟩ := fifteen_rows c (mem_Ico.mpr ⟨by omega,by omega⟩)
  have bb : B c = 2 := by rw [B,if_neg (by omega)]
  rw [bb] at u
  let s := m.divisors.filter (fun d => d*2000 ≤ m)
  have tail : 4*9^5 * (∑ d ∈ s, digProd d) ≤ (4*Short.top c+5*Short.full c)*5^0*9^(h+l+2) :=
    four_tail (l:=h+l+2) (j:=0) (B:=2) hm (by have := (mem_Ico.mp hc).1; omega)
      hk (by omega) r u s (fun d hd => (Nat.mem_divisors.mp (mem_filter.mp hd).1).1)
        (fun d hd => (mem_filter.mp hd).2)
  have head : (∑ q ∈ Ico 1 2000, via m q) ≤ worth vec p (m%100) * 9^l := by
    rw [worth,sum_mul]
    refine le_trans (sum_le_sum (fun _ hq => term_le hq hp lo hi)) ?_
    exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (le_refl _) (by decide))
      (fun _ _ _ => Nat.zero_le _)
  have a := (cofactor_sum (Q:=2000) hm).trans_lt
    (Nat.add_lt_add_right (head.trans_lt (Nat.mul_lt_mul_of_pos_right b (by positivity : 0 < 9^l)))
      (∑ d ∈ s, digProd d))
  have cmp := Nat.mul_le_mul_right (9^l) enough
  have cst := Nat.mul_le_mul_right (9^(h+2) * 9^l) hcst
  rw [show h+l+2=h+2+l by omega,pow_add 9 (h+2) l] at tail
  rw [show h+l+3=h+3+l by omega,pow_add 9 (h+3) l]
  linarith only [a,tail,cmp,cst]



#print axioms worth_pass
end RecordPacking.DoubleGrid
