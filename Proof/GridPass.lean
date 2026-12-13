import GridTable
import GridPack
namespace RecordPacking.Grid
open Finset Strips Short OMA.S_oeis_a397260

theorem leading {m q p l : ℕ} (hq : q ∈ Ico 1 1000) (eq : q*(m/q)=m)
    (lo : p*10^(l+5) ≤ m) (hi : m < (p+1)*10^(l+5)) :
    digProd (m/q/100) ≤ highCost p q * 9^l := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp hq
  have b (b u : ℕ) (hs : b*10^u=10^(l+3)) (h : b ≤ 10*q) :
      digProd (m/q/100) ≤ endpoint p q b * 9^u := by
    have z := high_interval (q:=q) (p:=p) (b:=b) (u:=2+u) (d:=m/q) h1
      (by rw [eq,pow_add 10 2 u, mul_assoc, mul_left_comm b,hs,← pow_add,show 2+(l+3)=l+5 by omega]; exact lo)
      (by rw [eq,pow_add 10 2 u, mul_assoc, mul_left_comm b,hs,← pow_add,show 2+(l+3)=l+5 by omega]; exact hi)
    rw [pow_add 10 2 u,← Nat.div_div_eq_div_mul] at z
    exact (digProd_suffix_bound _ _).trans (Nat.mul_le_mul_right _ (endpoint_bound h1 h z.1 z.2))
  unfold highCost
  rw [if_neg (by omega : ¬ q ≥ 1000)]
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

theorem term_le {m q p l : ℕ} (hq : q ∈ Ico 1 1000) (hp : 0 < p)
    (lo : p*10^(l+5) ≤ m) (hi : m < (p+1)*10^(l+5)) :
    via m q ≤ highCost p q * coeff (vec (q%100)) (m%100) * 9^l := by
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

theorem grid_pass {m T c p h l t : ℕ} (hc : c ∈ Ico 2 11) (hm : 0 < m)
    (hk : m < c*10^(h+l+5)) (hp : 0 < p)
    (lo : p*10^(l+5) ≤ m) (hi : m < (p+1)*10^(l+5))
    (enough : 100*t + cap100 c * 125 * 9^(h+2) ≤ 100*T*9^(h+3))
    (ok : check vec p t = true) : A m < T * 9^(h+l+3) := by
  have h10 := (mem_Ico.mp hc).2
  obtain ⟨r,u,hcst⟩ := fifteen_rows c (mem_Ico.mpr ⟨(mem_Ico.mp hc).1,by omega⟩)
  have bb : B c = 1 := by rw [B,if_pos (by omega)]
  rw [bb] at u
  let s := m.divisors.filter (fun d => d*1000 ≤ m)
  have tail : 4*9^5 * (∑ d ∈ s, digProd d) ≤ (4*Short.top c+5*Short.full c)*5^0*9^(h+l+2) :=
    four_tail (l:=h+l+2) (j:=0) (B:=1) hm (by have := (mem_Ico.mp hc).1; omega)
      hk (by omega) r u s (fun d hd => (Nat.mem_divisors.mp (mem_filter.mp hd).1).1)
        (fun d hd => (mem_filter.mp hd).2)
  have b : worth vec p (m%100) < t :=
    read_check (by omega) (fun a ha => (table a (mem_range.mpr ha)).1)
      (fun a ha i hi => (table a (mem_range.mpr ha)).2.1 i (mem_range.mpr hi)) ok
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

#print axioms grid_pass
end RecordPacking.Grid
