import Intervals
import RangeCore

namespace RecordPacking.Short
open Finset OMA.S_oeis_a397260

theorem simple_bound (n : ℕ) : digProd n ≤ max 1 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 10
    · by_cases z : n = 0
      · subst n; decide
      rw [single_dp n (mem_Ico.mpr ⟨by omega,hn⟩)]
      omega
    have eq := digProd_append (show 0 < n/10 by omega) (Nat.mod_lt n (by decide : 0 < 10))
    rw [Nat.div_add_mod'] at eq
    rw [eq]
    have b := ih (n/10) (by omega)
    exact (Nat.mul_le_mul (show n%10 ≤ 10 by omega) (show digProd (n/10) ≤ n/10 by omega)).trans (by omega)

theorem fast_bound (k n : ℕ) : digProd n ≤ fast k n := by
  induction k generalizing n with
  | zero => exact simple_bound n
  | succ k ih =>
    rw [fast]
    split
    · exact simple_bound n
    have eq := digProd_append (show 0 < n/10 by omega) (Nat.mod_lt n (by decide : 0 < 10))
    rw [Nat.div_add_mod'] at eq
    rw [eq]
    exact Nat.mul_le_mul_left _ (ih _)

def endpoint (p q b : ℕ) :=
  let y := ((p+1)*b-1)/q
  let z := fast 4 y
  let v := y/10*10
  if p*b < v*q then max z (fast 4 (v-1)) else z

theorem endpoint_bound {p q b x : ℕ} (hq : 0 < q) (hb : b ≤ 10*q)
    (lo : p*b/q ≤ x) (hi : x ≤ ((p+1)*b-1)/q) :
    digProd x ≤ endpoint p q b := by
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
  change digProd x ≤ if p*b < y/10*10*q then max (fast 4 y) (fast 4 (y/10*10-1)) else fast 4 y
  by_cases he : x/10=y/10
  · have h := (same_tens hxy he).trans (fast_bound 4 y)
    split <;> omega
  have lt : p*b < y/10*10*q := (Nat.div_lt_iff_lt_mul hq).mp (by omega)
  rw [if_pos lt]
  exact le_max_of_le_right ((same_tens (b:=y/10*10-1) (a:=x) (by omega) (by omega)).trans (fast_bound 4 _))

theorem cost_bound {m q p l : ℕ} (hq : q ∈ Ico 1 1000)
    (lo : p*10^(l+3) ≤ m) (hi : m < (p+1)*10^(l+3)) :
    via m q ≤ highCost p q * 9^l := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp hq
  unfold via
  split
  next hd =>
    have eq : q*(m/q)=m := Nat.mul_div_cancel' hd
    have b (b u : ℕ) (hs : b*10^u=10^(l+3)) (h : b ≤ 10*q) :
        digProd (m/q) ≤ endpoint p q b * 9^u := by
      have z := high_interval (q:=q) (p:=p) (b:=b) (u:=u) (d:=m/q) h1
        (by rw [eq,mul_assoc,hs]; exact lo) (by rw [eq,mul_assoc,hs]; exact hi)
      exact (digProd_suffix_bound _ _).trans (Nat.mul_le_mul_right _ (endpoint_bound h1 h z.1 z.2))
    unfold highCost
    rw [if_neg (by omega : ¬ q ≥ 1000)]
    by_cases t : q < 10
    · simp only [if_pos t]
      have r := b 10 (l+2) (by rw [pow_succ' 10 (l+2)]) (by omega)
      rw [pow_add 9 l 2] at r
      change digProd (m/q) ≤ endpoint p q 10 * 81 * 9^l
      exact r.trans_eq (by ring)
    simp only [if_neg t]
    by_cases t' : q < 100
    · simp only [if_pos t']
      have r := b 100 (l+1) (by rw [show l+3=l+1+2 by omega, pow_add 10 (l+1)]; ring) (by omega)
      rw [pow_succ 9 l] at r
      change digProd (m/q) ≤ endpoint p q 100 * 9 * 9^l
      exact r.trans_eq (by ring)
    simp only [if_neg t',mul_one]
    exact b 1000 l (by rw [pow_add]; ring) (by omega)
  · exact Nat.zero_le _

theorem tree_sum (p q i : ℕ) :
    tree p q i = ∑ k ∈ Ico q (q+2^i), highCost p k := by
  induction i generalizing q with
  | zero => simp [tree]
  | succ i ih =>
    rw [tree,ih,ih, sum_Ico_consecutive _ (Nat.le_add_right q (2^i)) (Nat.le_add_right (q+2^i) (2^i))]
    rw [pow_succ, show q+2^i+2^i=q+2^i*2 by omega]

end RecordPacking.Short
