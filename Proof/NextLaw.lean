import NextTail
namespace RecordPacking.Quarter.Next
open Grid (vec)
open Finset Strips Short DoubleGrid OMA.S_oeis_a397260

theorem updated {m q a k : ℕ} (hm : 200000 ≤ m) (hq : q ∈ Ico 1 2000)
    (hk : k≤2) (ha : m/100/10^k=a) :
    via m q ≤ revised a k (m%100) q := by
  obtain ⟨ql,qu⟩ := mem_Ico.mp hq
  unfold via
  split
  next hd =>
    have eq := Nat.mul_div_cancel' hd
    by_cases hz : k=0
    · subst k
      have he : a*100+m%100=m := by rw [← ha,pow_zero,Nat.div_one]; omega
      rw [revised,if_pos rfl,he,if_pos (Nat.mod_eq_zero_of_dvd hd)]
      exact fast_bound 6 _
    have low : 10^2 ≤ m/q := by
      rw [Nat.le_div_iff_mul_le ql]
      omega
    have hv := (Grid.table (q%100) (mem_range.mpr (by omega))).2.2 (m/q%100) (mem_range.mpr (by omega))
    rw [Nat.mod_mul_mod,Nat.mul_mod_mod,eq] at hv
    rw [chunk_spec 2 (m/q) low,revised,if_neg hz]
    refine Nat.mul_le_mul ?_ hv
    change digProd (m/q/100) ≤ _
    have hi (b u : ℕ) (hs : b*10^u=10^k) (h : b ≤ 10*q) :
        digProd (m/q/100) ≤ endpoint a q b * 9^u := by
      have e : m/q/100/10^u=m/100/10^u/q := by
        simp only [Nat.div_div_eq_div_mul]
        rw [show q*100*10^u=100*10^u*q by ring]
      have lo' : a*b ≤ m/100/10^u := by
        rw [Nat.le_div_iff_mul_le (by positivity),mul_assoc,hs,← ha]
        exact Nat.div_mul_le_self _ _
      have hi' : m/100/10^u < (a+1)*b := by
        rw [Nat.div_lt_iff_lt_mul (by positivity),mul_assoc,hs,← ha,
          ← Nat.div_lt_iff_lt_mul (by positivity)]
        omega
      have x := digProd_suffix_bound (m/q/100) u
      rw [e] at x
      exact x.trans (Nat.mul_le_mul_right _ (endpoint_bound ql h
        (Nat.div_le_div_right lo') (Nat.div_le_div_right (show m/100/10^u ≤ (a+1)*b-1 by omega))))
    split
    next h =>
      obtain ⟨rfl,_⟩ := h
      exact hi 10 1 (by decide) (by omega)
    next h =>
      have bd : 10^k ≤ 10*q := by
        rcases (show k=1 ∨ k=2 by omega) with rfl|rfl <;> omega
      simpa using hi (10^k) 0 (by simp) bd
  next => exact Nat.zero_le _

theorem exact_price {p r : ℕ} (hr : r < 100) (small : 81*DoubleGrid.bound p < Strips.base) :
    coeff (big vec p) r = worth vec p r := by
  have ok (a : ℕ) (h : a < 100) := (Grid.table a (mem_range.mpr h)).1
  have cap (i : ℕ) (hi : i < 100) : worth vec p i < Strips.base := by
    apply lt_of_le_of_lt _ small
    rw [worth,DoubleGrid.bound,total_eq,mul_sum]
    apply sum_le_sum
    intro q _
    rw [mul_comm 81]
    exact Nat.mul_le_mul_left _ ((Grid.table (q%100) (mem_range.mpr (by omega))).2.1 i (mem_range.mpr hi))
  rw [big_eq vec p ok,at_pos _ _ _ cap hr]

theorem direct_bound (m q : ℕ) : via m q ≤ raw m q := by
  unfold via raw
  by_cases h : q ∣ m
  · rw [if_pos h,if_pos (Nat.mod_eq_zero_of_dvd h)]
    exact fast_bound _ _
  · rw [if_neg h]
    exact Nat.zero_le _

theorem rescue {m : ℕ} (hm : 0 < m) (hu : m < 16000000)
    (check : total (raw m) 1 13 + 184320 < threshold m) :
    A m < threshold m := by
  have b := mass_cap (d:=2000) (t:=0) (k:=11) (Q:=8193) hm (by omega) (by decide) (by decide)
  rw [small4,zero_mul,zero_add] at b
  have u : (∑ q ∈ Ico 1 8193, via m q) ≤ total (raw m) 1 13 := by
    rw [total_eq]
    exact sum_le_sum (fun q _ => direct_bound _ q)
  exact ((cofactor_sum (Q:=8193) hm).trans (Nat.add_le_add u b)).trans_lt check

theorem rise {x y : ℕ} (h : x≤y) : threshold x ≤ threshold y := by
  unfold threshold
  split_ifs <;> omega

#print axioms rescue
#print axioms updated
#print axioms exact_price
end RecordPacking.Quarter.Next
