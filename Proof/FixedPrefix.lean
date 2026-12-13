import UniformTail
import ExcludedPair
namespace RecordPacking.Short.Fixed
open Finset OMA.S_oeis_a397260

/-- A single cofactor bound. The factor of 9 allows exact accounting
for a missing nine. A padded ending is tested even for non-coprime q. -/
def allowance (p r c e q : ℕ) : ℕ :=
  (range (10^3)).sup fun y =>
    if q*y % (10^3) = r then
      (if q*(p/q+1)=c*10^12 ∧ q*(10^3-y) ≤ e then 8 else 9) *
        digProd (p/q) * chunk 3 y
    else 0

def paired (p r c e : ℕ) : ℕ :=
  let z := allowance p r c e 1 + allowance p r c e 2
  if c=10 ∧ 9*10^12 ≤ p ∧ r%10=8 ∧ 2 ≤ e then min z (88*9^15) else z

theorem projection {m p r c e q l : ℕ}
    (hp : p=m/10^(3+l)) (hr : r=m%10^3)
    (he : m+e < c*10^(15+l)) (hq : 0 < q) (hqp : q ≤ p) :
    9*via m q ≤ allowance p r c e q * 9^l := by
  unfold via
  split
  next hdiv =>
    let d := m/q
    let y := d%10^3
    have hqd : q*d=m := Nat.mul_div_cancel' hdiv
    have hi : d / 10^(3+l) = p/q := by
      unfold d
      rw [hp, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm q]
    have hx : 0 < p/q := Nat.div_pos hqp hq
    have hd : 10^3 ≤ d := by
      have h : 1 ≤ d/10^(3+l) := by rw [hi]; exact hx
      rw [Nat.le_div_iff_mul_le (by positivity), one_mul] at h
      exact (Nat.pow_le_pow_right (by decide) (by omega : 3 ≤ 3+l)).trans h
    have hs : q*y % 10^3 = r := by unfold y; rw [Nat.mul_mod_mod,hqd,hr]
    have b := le_sup (f := fun u =>
        if q*u % (10^3) = r then
          (if q*(p/q+1)=c*10^12 ∧ q*(10^3-u) ≤ e then 8 else 9) *
            digProd (p/q) * chunk 3 u
        else 0) (mem_range.mpr (Nat.mod_lt d (by decide : 0 < 10^3)))
    change (if q*y % (10^3) = r then
        (if q*(p/q+1)=c*10^12 ∧ q*(10^3-y) ≤ e then 8 else 9) *
          digProd (p/q) * chunk 3 y else 0) ≤ allowance p r c e q at b
    rw [if_pos hs] at b
    refine le_trans ?_ (Nat.mul_le_mul_right (9^l) b)
    change 9*digProd d ≤ _
    split
    next hx' =>
      have t : q*d+e < q*((p/q+1)*10^(3+l)) := by
        rw [hqd, ← mul_assoc, hx'.1, mul_assoc, ← pow_add, ← Nat.add_assoc]
        exact he
      exact offset_save hx hd hi t hx'.2
    next =>
      have u := digProd_suffix_bound (d/10^3) l
      have eq : d/10^3/10^l=p/q := by rw [← hi,pow_add,← Nat.div_div_eq_div_mul]
      rw [eq] at u
      rw [chunk_spec 3 d hd]
      unfold y
      exact (Nat.mul_le_mul_left 9 (Nat.mul_le_mul_right _ u)).trans_eq (by ring)
  next => simp

theorem pair_projection {m p r c e l : ℕ}
    (hp : p=m/10^(3+l)) (hr : r=m%10^3)
    (he : m+e < c*10^(15+l)) (h2 : 2 ≤ p) :
    9*(via m 1+via m 2) ≤ paired p r c e * 9^l := by
  have b := Nat.add_le_add (projection hp hr he (by decide : 0 < 1) (by omega))
    (projection hp hr he (by decide : 0 < 2) h2)
  rw [← add_mul, ← mul_add] at b
  unfold paired
  dsimp only
  split
  next h =>
    obtain ⟨rfl,lo,tailH,off⟩ := h
    have low : 9*10^(14+l+1) ≤ m := by
      rw [hp,Nat.le_div_iff_mul_le (by positivity)] at lo
      exact (by convert lo using 1; ring)
    have high : m+2 < 10*10^(14+l+1) := by
      rw [show 14+l+1 = 15+l by omega]
      omega
    have last : m%10=8 := by
      rw [hr, Nat.mod_mod_of_dvd m (by decide : 10 ∣ 10^3)] at tailH
      exact tailH
    have key := joint_bound low high last
    have even : 2 ∣ m := ⟨m/10*5+4,by omega⟩
    have u : 9*(via m 1+via m 2) ≤ 88*9^15 * 9^l := by
      simp only [via, if_pos even, if_pos (one_dvd m),Nat.div_one]
      exact (Nat.mul_le_mul_left 9 key).trans_eq (by ring)
    rcases min_choice (allowance p r 10 e 1 + allowance p r 10 e 2) (88*9^15) with h|h
    · rw [h]; exact b
    · rw [h]; exact u
  next => exact b

/-- Only the last 12 integers of any leading interval require a
distinction based on the exact offset. -/
theorem near {m p r c e l : ℕ} (hp : p=m/10^(3+l)) (hr : r=m%10^3)
    (he : m+e+1 = c*10^(15+l)) (hs : e < 12) :
    p+1=c*10^12 ∧ r+e+1=10^3 := by
  have hl : 10^3 ≤ 10^(3+l) := Nat.pow_le_pow_right (by decide) (by omega)
  have hh : 0 < 10^(3+l) := by omega
  constructor
  · have h : m+e+1 = c*10^12*10^(3+l) := by rw [he]; ring
    have lo : p*10^(3+l) ≤ m := by rw [hp]; exact Nat.div_mul_le_self _ _
    have hi : m < (p+1)*10^(3+l) := by
      rw [← Nat.div_lt_iff_lt_mul hh, hp]; omega
    rcases lt_trichotomy (p+1) (c*10^12) with a|a|a
    · have z := Nat.mul_le_mul_right (10^(3+l)) (show p+1+1 ≤ c*10^12 by omega)
      rw [Nat.succ_mul] at z
      omega
    · exact a
    · have z := Nat.mul_le_mul_right (10^(3+l)) (show c*10^12 ≤ p by omega)
      omega
  · have h : m+e+1 = c*10^(12+l)*10^3 := by rw [he]; ring
    have u := congrArg (fun x => x % 10^3) h
    rw [Nat.mul_mod_left] at u
    omega

#print axioms pair_projection
end RecordPacking.Short.Fixed
