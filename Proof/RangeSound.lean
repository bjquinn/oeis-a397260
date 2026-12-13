import RangeLaw
namespace RecordPacking.Short
open Finset OMA.S_oeis_a397260

theorem clear_pass {m T c p h l : ℕ} (hc : c ∈ Ico 2 11) (hm : 0 < m)
    (hk : m < c*10^(h+l+3)) (lo : p * 10^(l+3) ≤ m) (hi : m < (p+1)*10^(l+3))
    (ok : passes T c p h = true) : A m < T * 9^(h+l+1) := by
  have h10 := (mem_Ico.mp hc).2
  obtain ⟨r,u,hcst⟩ := fifteen_rows c (mem_Ico.mpr ⟨(mem_Ico.mp hc).1,by omega⟩)
  have bb : B c = 1 := by rw [B,if_pos (by omega)]
  rw [bb] at u
  let s := m.divisors.filter (fun d => d*1000 ≤ m)
  have tail : 4*9^5 * (∑ d ∈ s, digProd d) ≤ (4*top c+5*full c)*5^0*9^(h+l) :=
    four_tail (l:=h+l) (j:=0) (B:=1) hm (by have := (mem_Ico.mp hc).1; omega)
      hk (by omega) r u s (fun d hd => (Nat.mem_divisors.mp (mem_filter.mp hd).1).1)
        (fun d hd => (mem_filter.mp hd).2)
  have head : (∑ q ∈ Ico 1 1000, via m q) ≤ tree p 1 10 * 9^l := by
    rw [tree_sum, sum_mul]
    refine le_trans (sum_le_sum (fun q hq => cost_bound hq lo hi)) ?_
    apply sum_le_sum_of_subset_of_nonneg
    · exact Ico_subset_Ico (le_refl _) (by decide)
    · exact fun _ _ _ => Nat.zero_le _
  have a : A m ≤ tree p 1 10 * 9^l + ∑ d ∈ s, digProd d :=
    (cofactor_sum (Q:=1000) hm).trans (Nat.add_le_add_right head _)
  unfold passes at ok
  have ok' := of_decide_eq_true ok
  rw [pow_add 9 h l] at tail
  rw [pow_succ 9 h] at ok'
  have cmp := Nat.mul_lt_mul_of_pos_right ok' (show 0 < (9:ℕ)^l by positivity)
  have cst := Nat.mul_le_mul_right (9^h * 9^l) hcst
  rw [pow_succ, pow_add]
  linarith only [a,tail,cmp,cst]

theorem clear_prefix {m T c p h l n : ℕ} (hc : c ∈ Ico 2 11) (hm : 0 < m)
    (hk : m < c*10^(h+l+3)) (lo : p * 10^(l+3) ≤ m) (hi : m < (p+1)*10^(l+3))
    (enough : n ≤ l) (ok : checkPrefix T c p h n = true) : A m < T * 9^(h+l+1) := by
  induction n generalizing l p h with
  | zero => exact clear_pass hc hm hk lo hi ok
  | succ n ih =>
    rw [checkPrefix,Bool.or_eq_true] at ok
    rcases ok with ok|ok
    · exact clear_pass hc hm hk lo hi ok
    cases l with
    | zero => omega
    | succ l =>
      let q := m/10^(l+3)
      have b : 0 < (10:ℕ)^(l+3) := by positivity
      have low : p*10 ≤ q := by
        rw [show l+1+3=l+3+1 by omega, pow_succ' 10 (l+3), ← mul_assoc] at lo
        exact (Nat.le_div_iff_mul_le b).mpr lo
      have up : q < (p+1)*10 := by
        rw [show l+1+3=l+3+1 by omega, pow_succ' 10 (l+3), ← mul_assoc] at hi
        exact (Nat.div_lt_iff_lt_mul b).mpr hi
      have sub := List.all_eq_true.mp ok (q-p*10) (List.mem_range.mpr (by omega))
      rw [Nat.add_sub_of_le low] at sub
      rw [show h+(l+1)=h+1+l by omega] at hk ⊢
      exact ih hk (Nat.div_mul_le_self _ _) ((Nat.div_lt_iff_lt_mul b).mp (by omega : m/10^(l+3) < q+1))
        (by omega) sub

end RecordPacking.Short
