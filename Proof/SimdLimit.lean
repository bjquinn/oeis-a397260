import SimdVec
namespace RecordPacking.Simd
open OMA.S_oeis_a397260

def raw (y : ℕ) := y%10 * digProd (y/10)
def prior (y : ℕ) :=
  raw y - (if digProd (y/10) ≤ raw y then digProd (y/10) else 0) + (if y < 2 then 1 else 0)

theorem raw_dp {y : ℕ} (hy : 0 < y) : digProd y = raw y := by
  unfold raw digProd
  rw [Nat.digits_def' (by decide : 1<10) hy,List.prod_cons]

theorem next_dp (y : ℕ) : raw y + (if y<1 then 1 else 0) = digProd y := by
  split
  next a => rw [show y=0 by omega]; decide
  next a => rw [add_zero,raw_dp (by omega : 0<y)]

theorem prev_le {x y : ℕ} (e : x/10=y/10) (h : x<y) :
    digProd x ≤ prior y := by
  by_cases z : x=0
  · subst x
    have a : y<10 := by omega
    have b : digProd (y/10)=1 := by rw [show y/10=0 by omega]; decide
    rw [prior,raw,b,mul_one,show digProd 0=1 by decide]
    split_ifs <;> omega
  have s : x%10+1≤y%10 := by omega
  rw [raw_dp (by omega : 0<x),prior,raw,raw,e]
  have b := Nat.mul_le_mul_right (digProd (y/10)) s
  rw [add_mul,one_mul] at b
  split_ifs <;> omega

theorem prior_le (y : ℕ) : prior y ≤ max 1 (digProd y) := by
  by_cases a : y<2
  · have b : y=0 ∨ y=1 := by omega
    rcases b with rfl|rfl <;> decide
  rw [prior,if_neg a,add_zero,← raw_dp (by omega : 0<y)]
  exact (Nat.sub_le _ _).trans (le_max_right _ _)

theorem product_limit {n j : ℕ} (h : n<10^j) : digProd n ≤ 9^j := by
  have a := digProd_suffix_bound n j
  rw [Nat.div_eq_of_lt h,show digProd 0=1 by decide,one_mul] at a
  exact a

def head (top q j : ℕ) := top / (10^j*q)
def remain (top q j : ℕ) := top % (10^j*q)
def price (top q j : ℕ) :=
  9^j * (if remain top q j ≤ 999998 then prior (head top q j) else 0)

def Limit (top q j b : ℕ) : Prop :=
  b ≤ 9^14 ∧ ∀ x, head (top-999999) q j ≤ x → x < head top q j → digProd x * 9^j ≤ b

theorem next_head (t q j : ℕ) : head t q (j+1) = head t q j / 10 := by
  rw [head,head,Nat.div_div_eq_div_mul,pow_succ,mul_right_comm]

theorem head_lt {top q j : ℕ} (bound : top<10^14) (hq : 0<q) (hj : j≤14) :
    head top q j < 10^(14-j) := by
  rw [head,Nat.div_lt_iff_lt_mul (by positivity),← mul_assoc,← pow_add,Nat.sub_add_cancel hj]
  exact bound.trans_le (Nat.le_mul_of_pos_right _ hq)

theorem price_le {top q j : ℕ} (bound : top<10^14) (hq : 0<q) (hj : j≤14) :
    price top q j ≤ 9^14 := by
  have a := product_limit (head_lt bound hq hj)
  have b : prior (head top q j) ≤ 9^(14-j) :=
    (prior_le _).trans (max_le (by exact Nat.one_le_pow _ _ (by decide)) a)
  rw [price]
  split
  · exact (Nat.mul_le_mul_left _ b).trans_eq (by rw [← pow_add,Nat.add_sub_of_le hj])
  · simp

theorem advance {top q j b : ℕ} (bound : top<10^14) (hq : 0<q) (hj : j≤14)
    (hb : Limit top q (j+1) b) :
    Limit top q j (max (price top q j) b) := by
  refine ⟨max_le (price_le bound hq hj) hb.1,?_⟩
  intro x lo hi
  by_cases e : x/10 = head top q j / 10
  · have low : (top-999999) / (10^j*q) < top / (10^j*q) := lo.trans_lt hi
    have u := (Nat.div_lt_iff_lt_mul (by positivity : 0<10^j*q)).mp low
    have r : remain top q j ≤ 999998 := by
      have v := Nat.mod_add_div top (10^j*q)
      rw [mul_comm (10^j*q)] at v
      unfold remain
      omega
    apply le_max_of_le_left
    rw [price,if_pos r,mul_comm]
    exact Nat.mul_le_mul_left _ (prev_le e hi)
  · apply le_max_of_le_right
    have t := hb.2 (x/10) (by rw [next_head]; omega) (by rw [next_head]; omega)
    have k := digProd_suffix_bound x 1
    rw [pow_one,pow_one] at k
    rw [pow_succ' 9,← mul_assoc] at t
    exact (Nat.mul_le_mul_right _ k).trans t

#print axioms advance
end RecordPacking.Simd
