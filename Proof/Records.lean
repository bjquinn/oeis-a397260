import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# OEIS A397260: indices of records in A093811

Source: https://oeis.org/A397260
Credit: Sudharsan Rajendiran

A093811(n) is the sum of the digital products (A007954) of the divisors of `n`. A397260 lists the
indices of records in A093811, i.e. the `n ≥ 1` with `A093811(m) < A093811(n)` for all `1 ≤ m < n`.
The OEIS entry conjectures that the following numbers are always in this sequence:
`8*10^k - 2` and `16*10^k - 4` for all `k ≥ 0`; `10^k - 4` and `6*10^k - 12` for all `k ≥ 1`;
and `10^k - 2` for all `k > 4`. We state these five families as a conjunction. (The entry also gives
a longer, informally described list of digit patterns; we do not include it.)

Conventions: the digital product of `m` is the product of its decimal digits
(`(Nat.digits 10 m).prod`); a record index is strict (`A093811(m) < A093811(n)` for all smaller
positive `m`).
-/

namespace OMA.S_oeis_a397260

/-- A007954: the product of the decimal digits of `m`. -/
def digProd (m : ℕ) : ℕ := (Nat.digits 10 m).prod

/-- A093811(n): the sum of the digital products of the divisors of `n`. -/
def A (n : ℕ) : ℕ := ∑ d ∈ n.divisors, digProd d

/-- `n` is a term of A397260: an index of a record in A093811. -/
def IsRecord (n : ℕ) : Prop := 0 < n ∧ ∀ m : ℕ, 0 < m → m < n → A m < A n

end OMA.S_oeis_a397260


/- For a leading digit a, a divisor spacing of a^2 slots gives rise to
   this small weighted packing problem on the 100 pairs of decimal digits. -/
namespace RecordPacking
open Finset OMA.S_oeis_a397260

def wt (r : ℕ) : ℕ := r % 10 * (r / 10)

-- Each row is a base-4096 encoding, little-endian, of the upper bounds
-- for prefixes of lengths 0 through 100. See generate.py for a reproducer.
def row (a : ℕ) : ℕ :=
  if a = 1 then 0x7e97987507116db6ae68a66f65d65465460c5cc59456453c51c5044f44ec4ec4ad47544441a3f73db3c63b83b13b137b34b3212fd2df2c72b52a92a32a327624e22b20d1f41e01d11c71c21c219e17e16214a13612611a11210e10e0f30db0c60b40a509909008a08708707506505704b04103903302f02d02d02401c01500f00a006003001000000000000000000000000000000000000 else
  if a = 2 then 0x27726525323122621d2141fb1f91f91f91e91d91bb1b11a91a118b18918918917b16d15314a14313c12912712712711b10f0f90f10eb0e50d50d30d30d30c90bf0ad0a60a109c08f08d08d08d08507d06f06906506105705505505504f04903f03a03703402d02b02b02b02702301c01901701501000f00f00f00c00a008006004003002001000000000000000000000000000000000000 else
  if a = 3 then 0x19518c17b16314514414414414414414413c12d1180fe0fc0fc0fc0fc0fc0fc0f50e80d60c00bd0bd0bd0bd0bd0bd0b70ac09d08b08708708708708708708207906d05f05a05a05a05a05a05a05604f04603c03603603603603603603302e02802201c01b01b01b01b01b01901601301000d00a009009009009008007006005004003002001000000000000000000000000000000000000 else
  if a = 4 then 0xe10d80cf0c60bd0b70b70b70b70b70b70af0a709f09709009009009009009008908207b07406f06f06f06f06f06f06906305d05705105105105105105104c04704203d03903903903903903903503102d02902402402402402402402101e01b01801501501501501501501200f00c00a009009009009009009008007006005004003002001000000000000000000000000000000000000 else
  if a = 5 then 0xa609d09408b08708708708708708708707f07706f06c06c06c06c06c06c06c06505e05705505505505505505505504f04904303f03f03f03f03f03f03f03a03503002d02d02d02d02d02d02d02902502101f01f01f01f01f01f01f01b01701301201201201201201201201000e00c00a009009009009009009008007006005004003002001000000000000000000000000000000000000 else
  if a = 6 then 0x8707e07506f06f06f06f06f06f06f06f06705f05a05a05a05a05a05a05a05a05304c04804804804804804804804804203c03603603603603603603603603102c02702702702702702702702702201d01b01b01b01b01b01b01b01b01801501201201201201201201201201000e00c00a009009009009009009008007006005004003002001000000000000000000000000000000000000 else
  if a = 7 then 0x7506c06306306306306306306306306305b05105105105105105105105105104a04103f03f03f03f03f03f03f03f03903202d02d02d02d02d02d02d02d02802402402402402402402402402402001c01b01b01b01b01b01b01b01b01801501201201201201201201201201000e00c00a009009009009009009008007006005004003002001000000000000000000000000000000000000 else
  if a = 8 then 0x6305a05205205205205205205205205204904404404404404404404404404403c03603603603603603603603603603002d02d02d02d02d02d02d02d02d02802402402402402402402402402402001c01b01b01b01b01b01b01b01b01801501201201201201201201201201000e00c00a009009009009009009008007006005004003002001000000000000000000000000000000000000 else
  if a = 9 then 0x5904f04804804804804804804804804804003f03f03f03f03f03f03f03f03f03803603603603603603603603603603002d02d02d02d02d02d02d02d02d02802402402402402402402402402402001c01b01b01b01b01b01b01b01b01801501201201201201201201201201000e00c00a009009009009009009008007006005004003002001000000000000000000000000000000000000 else
  0

def cap (a t : ℕ) : ℕ := row a / 4096 ^ t % 4096

def good (a i : ℕ) : Bool :=
  decide (cap a i ≤ cap a (i+1) ∧
    cap a (i+1-a*a) + wt i ≤ cap a (i+1))

def test (a : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => good a i && test a i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem checked : ∀ a ∈ Ico 1 10, test a 100 = true := by decide +kernel

theorem good_of_test {a i t : ℕ} (h : test a t = true) (hi : i < t) :
    good a i = true := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [test, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e | e
    · exact e.symm ▸ h.1
    · exact ih h.2 e

theorem pack (a : ℕ) (ha : a ∈ Ico 1 10) (t : ℕ) (ht : t ≤ 100)
    (s : Finset ℕ) (hb : ∀ i ∈ s, i < t)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i < j → i+a*a ≤ j) :
    ∑ i ∈ s, wt i ≤ cap a t := by
  induction t using Nat.strong_induction_on generalizing s with
  | h t ih =>
    cases t with
    | zero =>
      have : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun i h => by have := hb i h; omega)
      simp [this]
    | succ t =>
      have c := good_of_test (i := t) (checked a ha) (by omega)
      rw [good, decide_eq_true_eq] at c
      by_cases h : t ∈ s
      · have hpos := (mem_Ico.mp ha).1
        have hlt : t+1-a*a < t+1 := Nat.sub_lt (by omega) (by positivity)
        have sub : ∀ i ∈ s.erase t, i < t+1-a*a := by
          intro i hi
          obtain ⟨hne, hm⟩ := mem_erase.mp hi
          have hi' := hb i hm
          have := sep i hm t h (by omega)
          omega
        rw [← sum_erase_add _ _ h]
        exact (Nat.add_le_add_right (ih _ hlt (by omega) _ sub
          (fun i hi j hj => sep i (mem_of_mem_erase hi) j (mem_of_mem_erase hj))) _).trans c.2
      · apply le_trans _ c.1
        apply ih t (by omega) (by omega) s _ sep
        intro i hi
        have hi' := hb i hi
        exact lt_of_le_of_ne (by omega) (by rintro rfl; contradiction)

theorem total_cost : (∑ a ∈ Ico 1 10, a * cap a 100) = 9454 := by decide +kernel
end RecordPacking


namespace RecordPacking
open Finset OMA.S_oeis_a397260

-- Adapted from @IbnouT, with the registered digProd definition.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a093811.R1.H3.R1.H3.lean (via LTS Wiki)
theorem sum_tens {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    (∑ v ∈ range (n*10), f v) =
      ∑ p ∈ range n, ∑ d ∈ range 10, f (p*10+d) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ (fun p => ∑ d ∈ range 10, f (p*10+d)) n]

theorem digProd_append {a d : ℕ} (ha : 0<a) (hd : d<10) :
    digProd (a*10+d) = d*digProd a := by
  unfold digProd
  rw [Nat.digits_def' (by decide : 1<10) (by omega : 0<a*10+d), List.prod_cons]
  rw [show (a*10+d)%10=d by omega, show (a*10+d)/10=a by omega]

theorem digProd_suffix_bound (n s : ℕ) : digProd n ≤ digProd (n/10^s)*9^s := by
  induction s generalizing n with
  | zero => simp
  | succ s ih =>
    have h : digProd n ≤ digProd (n/10)*9 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [digProd]
      unfold digProd
      rw [Nat.digits_def' (by decide : 1<10) (Nat.pos_of_ne_zero hn), List.prod_cons, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    calc
      _ ≤ _ := h.trans (Nat.mul_le_mul_right 9 (ih (n/10)))
      _ = _ := by rw [Nat.div_div_eq_div_mul, pow_succ' 10, pow_succ 9, Nat.mul_assoc]


def pad (d t : ℕ) := d * 10^t + (10^t - 1)
def slot (d j l : ℕ) := pad d (j+2) / 10^l

theorem pad_dp (d t : ℕ) (hd : 0 < d) : digProd (pad d t) = digProd d * 9^t := by
  induction t with
  | zero => simp [pad]
  | succ t ih =>
    have ht : 0 < 10^t := by positivity
    have hp : 0 < pad d t := by unfold pad; positivity
    have eq : pad d (t+1) = pad d t * 10 + 9 := by
      unfold pad
      rw [pow_succ, ← mul_assoc]
      omega
    rw [eq, digProd_append hp (by decide), ih, pow_succ]
    ring

theorem slot_bounds {d l : ℕ} (j : ℕ) (hd : 10^l ≤ d) (ht : d < 10^(l+1)) :
    10^j ≤ slot d j l / 100 ∧ slot d j l / 100 < 10^(j+1) := by
  have h : 0 < 10^l := by positivity
  have hp : 0 < 10^(j+2) := by positivity
  unfold slot pad
  rw [Nat.le_div_iff_mul_le (by decide), Nat.le_div_iff_mul_le h,
    Nat.div_lt_iff_lt_mul (by decide), Nat.div_lt_iff_lt_mul h]
  constructor
  · calc
      _ = 10^l * 10^(j+2) := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ hd).trans (by omega)
  · have he : 10^(j+1)*100*10^l = 10^(l+1)*10^(j+2) := by ring
    rw [he]
    have := Nat.mul_le_mul_right (10^(j+2)) (show d+1 ≤ 10^(l+1) from ht)
    rw [Nat.succ_mul] at this
    omega

theorem lead_bound {d j l a : ℕ} (h : a * 10^j ≤ slot d j l / 100) :
    a * 10^l ≤ d := by
  have hp : 0 < 10^(j+2) := by positivity
  unfold slot pad at h
  rw [Nat.le_div_iff_mul_le (by decide), Nat.le_div_iff_mul_le (by positivity)] at h
  rw [show a*10^j*100*10^l = (a*10^l)*10^(j+2) by ring] at h
  by_contra! bad
  have := Nat.mul_le_mul_right (10^(j+2)) (show d+1 ≤ a * 10^l from bad)
  rw [Nat.succ_mul] at this
  omega

theorem divisor_space {n d e : ℕ} (hn : 0 < n) (hd : d ∣ n) (he : e ∣ n)
    (h : d < e) : d*e ≤ (e-d)*n := by
  obtain ⟨q, hq⟩ := hd
  obtain ⟨r, hr⟩ := he
  have hq' : r < q := by
    by_contra! h'
    have := Nat.mul_le_mul_left d h'
    have hrp : 0 < r := Nat.pos_of_ne_zero (by intro z; rw [z,mul_zero] at hr; omega)
    have := Nat.mul_lt_mul_of_pos_right h hrp
    omega
  have b := Nat.mul_le_mul_left (d*e) (show r+1 ≤ q from hq')
  rw [Nat.mul_succ, show d*e*r = d*n by rw [mul_assoc,←hr],
    show d*e*q = e*n by rw [mul_comm d e,mul_assoc,←hq]] at b
  rw [Nat.sub_mul]
  omega

theorem slot_gap {n d e a l j : ℕ} (hn : 0 < n) (hnk : n < 10^(l+j+2))
    (hd : d ∣ n) (he : e ∣ n) (h : d < e) (ha : a * 10^l ≤ d) :
    slot d j l + a*a ≤ slot e j l := by
  have hl : 0 < 10^l := by positivity
  have hs : a*a * 10^l ≤ (e-d) * 10^(j+2) := by
    apply Nat.le_of_mul_le_mul_right _ hl
    calc
      _ = (a * 10^l)*(a * 10^l) := by ring
      _ ≤ d*e := Nat.mul_le_mul ha (ha.trans h.le)
      _ ≤ (e-d)*n := divisor_space hn hd he h
      _ ≤ (e-d)*10^(l+j+2) := Nat.mul_le_mul_left _ hnk.le
      _ = _ := by ring
  unfold slot
  apply (Nat.le_div_iff_mul_le hl).mpr
  rw [Nat.add_mul]
  refine (Nat.add_le_add (Nat.div_mul_le_self _ _) hs).trans ?_
  unfold pad
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right (10^(j+2)) h.le
  omega

theorem mass (a j : ℕ) (ha : 0 < a) :
    ∑ u ∈ Ico (a*10^j) ((a+1)*10^j), digProd u = digProd a * 45^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have H : ∀ x : ℕ, a * 10^j ≤ x →
        ∑ i ∈ range 10, digProd (x*10+i) = digProd x * 45 := by
      intro x hx
      have hx' : 0 < x := lt_of_lt_of_le (by positivity) hx
      rw [mul_comm (digProd x) 45, ← show (∑ i ∈ range 10, i) = 45 by decide, sum_mul]
      exact sum_congr rfl (fun i hi => digProd_append hx' (mem_range.mp hi))
    have aux (b c : ℕ) (hb : a*10^j ≤ b) (hc : b ≤ c) :
        ∑ x ∈ Ico (b*10) (c*10), digProd x = (∑ x ∈ Ico b c, digProd x)*45 := by
      apply Nat.add_left_cancel (n := ∑ x ∈ range (b*10), digProd x)
      rw [sum_range_add_sum_Ico _ (Nat.mul_le_mul_right _ hc), sum_tens, sum_tens,
        ← sum_range_add_sum_Ico (fun x => ∑ i ∈ range 10, digProd (x*10+i)) hc, sum_mul]
      exact congrArg (_ + ·) (sum_congr rfl fun x hx => H x (hb.trans (mem_Ico.mp hx).1))
    rw [pow_succ,← mul_assoc,← mul_assoc,aux _ _ le_rfl (Nat.mul_le_mul_right _ (by omega)),ih,pow_succ]
    ring
end RecordPacking

namespace RecordPacking
open Finset OMA.S_oeis_a397260

theorem two (u i : ℕ) (hu : 0 < u) (hi : i < 100) :
    digProd (u*100+i) = wt i * digProd u := by
  rw [show u*100+i = (u*10+i/10)*10+i%10 by omega,
    digProd_append (by omega) (by omega), digProd_append hu (by omega)]
  unfold wt
  ring

theorem fibre {s : Finset ℕ} {l j n a u : ℕ} (hu : 0 < u)
    (ha : a ∈ Ico 1 10) (hua : a * 10^j ≤ u)
    (hn : 0 < n) (hk : n < 10^(l+j+2))
    (hd : ∀ d ∈ s, d ∣ n) (hf : ∀ d ∈ s, slot d j l / 100 = u) :
    (∑ d ∈ s, digProd d) * 9^(j+2) ≤ cap a 100 * digProd u * 9^l := by
  let f : ℕ → ℕ := fun d => slot d j l % 100
  have he (d : ℕ) (h : d ∈ s) : slot d j l = u*100 + f d := by
    have := hf d h
    unfold f
    omega
  have hp : 0 < a := (mem_Ico.mp ha).1
  have hsep {d e : ℕ} (h : d ∈ s) (g : e ∈ s) (hlt : d < e) : f d + a*a ≤ f e := by
    have v := slot_gap hn hk (hd d h) (hd e g) hlt (lead_bound (hua.trans_eq (hf d h).symm))
    rw [he _ h, he _ g] at v
    omega
  have pos : 0 < a*a := by positivity
  have hinj : Set.InjOn f ↑s := by
    intro d h e g eq
    rcases lt_trichotomy d e with b|b|b
    · have := hsep h g b; omega
    · exact b
    · have := hsep g h b; omega
  have hpack : ∑ i ∈ s.image f, wt i ≤ cap a 100 := by
    apply pack a ha 100 le_rfl
    · intro i h
      obtain ⟨d,_,rfl⟩ := mem_image.mp h
      exact Nat.mod_lt _ (by decide)
    · intro i hi r hr hlt
      obtain ⟨d,h,rfl⟩ := mem_image.mp hi
      obtain ⟨e,g,rfl⟩ := mem_image.mp hr
      rcases lt_trichotomy d e with b|b|b
      · exact hsep h g b
      · subst d; omega
      · have := hsep g h b; omega
  rw [sum_image hinj] at hpack
  refine le_trans ?_ (Nat.mul_le_mul_right (9^l) (Nat.mul_le_mul_right (digProd u) hpack))
  rw [sum_mul, sum_mul, sum_mul]
  refine sum_le_sum fun d h => ?_
  have b := digProd_suffix_bound (pad d (j+2)) l
  rw [pad_dp d _ (Nat.pos_of_dvd_of_pos (hd d h) hn), ← show slot d j l = pad d (j+2) / 10^l from rfl,
    he d h, two u _ hu (Nat.mod_lt _ (by decide))] at b
  exact b

theorem single_dp (a : ℕ) (ha : a ∈ Ico 1 10) : digProd a = a := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp ha
  unfold digProd
  rw [Nat.digits_def' (by decide : 1 < 10) lo, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi]
  simp

theorem sector {s : Finset ℕ} {l j n a : ℕ} (ha : a ∈ Ico 1 10)
    (hn : 0 < n) (hk : n < 10^(l+j+2)) (hd : ∀ d ∈ s, d ∣ n)
    (hf : ∀ d ∈ s, slot d j l / 100 / 10^j = a) :
    (∑ d ∈ s, digProd d) * 9^(j+2) ≤ (a * cap a 100) * (45^j * 9^l) := by
  let I := Ico (a*10^j) ((a+1)*10^j)
  have hl : 0 < 10^j := by positivity
  have ha' : 0 < a := (mem_Ico.mp ha).1
  have hmap : ∀ d ∈ s, slot d j l / 100 ∈ I := by
    intro d h
    apply mem_Ico.mpr
    have := hf d h
    rw [← Nat.le_div_iff_mul_le hl, ← Nat.div_lt_iff_lt_mul hl]
    omega
  rw [← sum_fiberwise_of_maps_to hmap digProd, sum_mul]
  calc
    _ ≤ ∑ u ∈ I, cap a 100 * digProd u * 9^l := by
      apply sum_le_sum
      intro u g
      have up : 0 < u := lt_of_lt_of_le (by positivity) (mem_Ico.mp g).1
      exact fibre up ha (mem_Ico.mp g).1 hn hk
        (fun d h => hd d (mem_filter.mp h).1) (fun d h => (mem_filter.mp h).2)
    _ = _ := by
      unfold I
      rw [← sum_mul, ← mul_sum, mass _ _ ha', single_dp a ha]
      ring

theorem layer {s : Finset ℕ} {l j n : ℕ} (hn : 0 < n) (hk : n < 10^(l+j+2))
    (hd : ∀ d ∈ s, d ∣ n) (hs : ∀ d ∈ s, 10^l ≤ d ∧ d < 10^(l+1)) :
    9^2 * (∑ d ∈ s, digProd d) ≤ 9454 * 5^j * 9^l := by
  have hl : 0 < 10^j := by positivity
  have hmap : ∀ d ∈ s, slot d j l / 100 / 10^j ∈ Ico 1 10 := by
    intro d h
    have b := slot_bounds j (hs d h).1 (hs d h).2
    rw [pow_succ' 10 j] at b
    rw [mem_Ico, Nat.le_div_iff_mul_le hl, Nat.div_lt_iff_lt_mul hl, one_mul]
    exact b
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 9^j)
  calc
    _ = (∑ d ∈ s, digProd d) * 9^(j+2) := by ring
    _ ≤ ∑ a ∈ Ico 1 10, (a * cap a 100) * (45^j * 9^l) := by
      rw [← sum_fiberwise_of_maps_to hmap digProd, sum_mul]
      exact sum_le_sum fun a ha => sector ha hn hk
        (fun d h => hd d (mem_filter.mp h).1) (fun d h => (mem_filter.mp h).2)
    _ = _ := by
      rw [← sum_mul, total_cost, show 45^j = 5^j*9^j by rw [← mul_pow]; rfl]
      ring
end RecordPacking

namespace RecordPacking
open Finset OMA.S_oeis_a397260

/-- Total contribution below a decimal cutoff. -/
theorem below (l j n : ℕ) (hn : 0 < n) (hk : n < 10^(l+j+1))
    (s : Finset ℕ) (hd : ∀ d ∈ s, d ∣ n) (hs : ∀ d ∈ s, d < 10^l) :
    324 * (∑ d ∈ s, digProd d) ≤ 9454 * 5^j * 9^l := by
  induction l generalizing j s with
  | zero =>
    have : s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i h
      have := Nat.pos_of_dvd_of_pos (hd i h) hn
      have hi := hs i h
      simp at hi
      omega
    simp [this]
  | succ l ih =>
    have upper := layer (l:=l) (j:=j) (s := s.filter (fun d => ¬d < 10^l)) hn
      (by rwa [show l+j+2 = l+1+j+1 by omega])
      (fun d h => hd d (mem_filter.mp h).1)
      (fun d h => ⟨le_of_not_gt (mem_filter.mp h).2,hs d (mem_filter.mp h).1⟩)
    have lower := ih (j+1) (by rwa [show l+(j+1)+1 = l+1+j+1 by omega])
      (s.filter (fun d => d < 10^l)) (fun d h => hd d (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2)
    rw [← sum_filter_add_sum_filter_not s (fun d => d < 10^l) digProd, pow_succ]
    rw [pow_succ] at lower
    linarith only [lower, upper]

/-- Leading digits of divisors in the top decade sum to at most
    9 + 4 + 3 + 2 + 1 + 1 + 1 + 1 + 1. -/
theorem top (l n : ℕ) (hn : 0 < n) (hk : n < 10^(l+1))
    (s : Finset ℕ) (hd : ∀ d ∈ s, d ∣ n) (hs : ∀ d ∈ s, 10^l ≤ d) :
    (∑ d ∈ s, digProd d) ≤ 23 * 9^l := by
  let q := fun d => n/d
  have hl : 0 < 10^l := by positivity
  have hq (d : ℕ) (h : d ∈ s) : d * q d = n := Nat.mul_div_cancel' (hd d h)
  have pos (d : ℕ) (h : d ∈ s) : 0 < q d :=
    Nat.div_pos (Nat.le_of_dvd hn (hd d h)) (Nat.pos_of_dvd_of_pos (hd d h) hn)
  have inj : Set.InjOn q ↑s := by
    intro d h e g eq
    exact Nat.eq_of_mul_eq_mul_right (pos e g) (by rw [← eq,hq d h,eq,hq e g])
  have digits (d : ℕ) (h : d ∈ s) : 0 < d/10^l ∧ d/10^l*q d ≤ 9 := by
    refine ⟨Nat.div_pos (hs d h) hl, Nat.le_of_lt_succ ?_⟩
    apply (Nat.mul_lt_mul_left hl).mp
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_div_le d (10^l))).trans_lt
      (by rw [hq d h, ← pow_succ]; exact hk)
  have sub : s.image q ⊆ Ico 1 10 := by
    intro i hi
    obtain ⟨d,h,rfl⟩ := mem_image.mp hi
    have b := digits d h
    exact mem_Ico.mpr ⟨pos d h, lt_of_le_of_lt (Nat.le_mul_of_pos_left _ b.1) (by omega)⟩
  have u : (∑ d ∈ s, 9/q d) ≤ 23 := by
    rw [← sum_image (f:=fun i => 9/i) inj]
    exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans
      (show (∑ i ∈ Ico 1 10, 9/i) ≤ 23 by decide)
  refine le_trans ?_ (Nat.mul_le_mul_right (9^l) u)
  rw [sum_mul]
  refine sum_le_sum fun d h => ?_
  have b := digits d h
  have v := (Nat.le_div_iff_mul_le (pos d h)).mpr b.2
  have t := digProd_suffix_bound d l
  have r := Nat.le_trans (Nat.le_mul_of_pos_right _ (pos d h)) b.2
  rw [single_dp _ (mem_Ico.mpr ⟨b.1, by omega⟩)] at t
  exact t.trans (Nat.mul_le_mul_right _ v)

theorem global_bound {n k : ℕ} (hn : 0 < n) (hk : n < 10^k) :
    1458 * A n ≤ 8453 * 9^k := by
  cases k with
  | zero => simp at hk; omega
  | succ k =>
    have lo := below k 0 n hn hk (n.divisors.filter (fun d => d < 10^k))
      (fun d h => (Nat.mem_divisors.mp (mem_filter.mp h).1).1) (fun _ h => (mem_filter.mp h).2)
    have hi := top k n hn hk (n.divisors.filter (fun d => ¬d < 10^k))
      (fun d h => (Nat.mem_divisors.mp (mem_filter.mp h).1).1)
      (fun _ h => le_of_not_gt (mem_filter.mp h).2)
    unfold A
    rw [← sum_filter_add_sum_filter_not n.divisors (fun d => d < 10^k) digProd, pow_succ]
    norm_num at lo
    linarith only [lo,hi]

-- The first hypothesis of proposed reduction #224926, exactly as filed.
theorem fewer_digits : ∀ k : ℕ, 4 < k → ∀ m : ℕ, 0 < m → m < 10 ^ (k - 1) →
    A m ≤ 12 * 9 ^ (k - 1) + 2 := by
  intro k _ m hm h
  have := global_bound hm h
  omega
end RecordPacking

namespace RecordPacking
open Finset OMA.S_oeis_a397260

def boost (a : ℕ) : ℕ :=
  if a = 1 then 1 else if a = 2 then 3 else if a = 3 then 5 else
  if a = 4 then 6 else if a = 5 then 8 else 9

theorem boost_spec : ∀ a ∈ Ico 1 10, boost a ∈ Ico 1 10 ∧ boost a * boost a ≤ 3*(a*a) := by decide
theorem boost_cost : (∑ a ∈ Ico 1 10, a * cap (boost a) 100) = 7038 := by decide +kernel

theorem triple_gap {n d e a l j : ℕ} (hg : boost a * boost a ≤ 3*(a*a)) (hn : 0 < n) (hnk : 3*n < 10^(l+j+2))
    (hd : d ∣ n) (he : e ∣ n) (h : d < e) (ha : a * 10^l ≤ d) :
    slot d j l + boost a * boost a ≤ slot e j l := by
  have hl : 0 < 10^l := by positivity
  have hs : boost a * boost a * 10^l ≤ (e-d) * 10^(j+2) := by
    apply Nat.le_of_mul_le_mul_right _ hl
    calc
      _ ≤ 3*(a*a) * 10^l * 10^l := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hg)
      _ = 3*((a * 10^l)*(a * 10^l)) := by ring
      _ ≤ 3*(d*e) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul ha (ha.trans h.le))
      _ ≤ 3*((e-d)*n) := Nat.mul_le_mul_left 3 (divisor_space hn hd he h)
      _ = (e-d)*(3*n) := by ring
      _ ≤ (e-d)*10^(l+j+2) := Nat.mul_le_mul_left _ hnk.le
      _ = _ := by ring
  unfold slot
  apply (Nat.le_div_iff_mul_le hl).mpr
  rw [Nat.add_mul]
  refine (Nat.add_le_add (Nat.div_mul_le_self _ _) hs).trans ?_
  unfold pad
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right (10^(j+2)) h.le
  omega

theorem sharp_fibre {s : Finset ℕ} {l j n a u : ℕ} (hu : 0 < u)
    (ha : a ∈ Ico 1 10) (hua : a * 10^j ≤ u)
    (hn : 0 < n) (hk : 3*n < 10^(l+j+2))
    (hd : ∀ d ∈ s, d ∣ n) (hf : ∀ d ∈ s, slot d j l / 100 = u) :
    (∑ d ∈ s, digProd d) * 9^(j+2) ≤ cap (boost a) 100 * digProd u * 9^l := by
  let f : ℕ → ℕ := fun d => slot d j l % 100
  have he (d : ℕ) (h : d ∈ s) : slot d j l = u*100 + f d := by
    have := hf d h
    unfold f
    omega
  obtain ⟨hb,hg⟩ := boost_spec a ha
  have hp : 0 < boost a := (mem_Ico.mp hb).1
  have hsep {d e : ℕ} (h : d ∈ s) (g : e ∈ s) (hlt : d < e) : f d + boost a * boost a ≤ f e := by
    have v := triple_gap hg hn hk (hd d h) (hd e g) hlt (lead_bound (hua.trans_eq (hf d h).symm))
    rw [he _ h, he _ g] at v
    omega
  have pos : 0 < boost a * boost a := by positivity
  have hinj : Set.InjOn f ↑s := by
    intro d h e g eq
    rcases lt_trichotomy d e with b|b|b
    · have := hsep h g b; omega
    · exact b
    · have := hsep g h b; omega
  have hpack : ∑ i ∈ s.image f, wt i ≤ cap (boost a) 100 := by
    apply pack (boost a) hb 100 le_rfl
    · intro i h
      obtain ⟨d,_,rfl⟩ := mem_image.mp h
      exact Nat.mod_lt _ (by decide)
    · intro i hi r hr hlt
      obtain ⟨d,h,rfl⟩ := mem_image.mp hi
      obtain ⟨e,g,rfl⟩ := mem_image.mp hr
      rcases lt_trichotomy d e with b|b|b
      · exact hsep h g b
      · subst d; omega
      · have := hsep g h b; omega
  rw [sum_image hinj] at hpack
  refine le_trans ?_ (Nat.mul_le_mul_right (9^l) (Nat.mul_le_mul_right (digProd u) hpack))
  rw [sum_mul, sum_mul, sum_mul]
  refine sum_le_sum fun d h => ?_
  have b := digProd_suffix_bound (pad d (j+2)) l
  rw [pad_dp d _ (Nat.pos_of_dvd_of_pos (hd d h) hn), ← show slot d j l = pad d (j+2) / 10^l from rfl,
    he d h, two u _ hu (Nat.mod_lt _ (by decide))] at b
  exact b

theorem sharp_sector {s : Finset ℕ} {l j n a : ℕ} (ha : a ∈ Ico 1 10)
    (hn : 0 < n) (hk : 3*n < 10^(l+j+2)) (hd : ∀ d ∈ s, d ∣ n)
    (hf : ∀ d ∈ s, slot d j l / 100 / 10^j = a) :
    (∑ d ∈ s, digProd d) * 9^(j+2) ≤ (a * cap (boost a) 100) * (45^j * 9^l) := by
  let I := Ico (a*10^j) ((a+1)*10^j)
  have hl : 0 < 10^j := by positivity
  have ha' : 0 < a := (mem_Ico.mp ha).1
  have hmap : ∀ d ∈ s, slot d j l / 100 ∈ I := by
    intro d h
    apply mem_Ico.mpr
    have := hf d h
    rw [← Nat.le_div_iff_mul_le hl, ← Nat.div_lt_iff_lt_mul hl]
    omega
  rw [← sum_fiberwise_of_maps_to hmap digProd, sum_mul]
  calc
    _ ≤ ∑ u ∈ I, cap (boost a) 100 * digProd u * 9^l := by
      apply sum_le_sum
      intro u g
      have up : 0 < u := lt_of_lt_of_le (by positivity) (mem_Ico.mp g).1
      exact sharp_fibre up ha (mem_Ico.mp g).1 hn hk
        (fun d h => hd d (mem_filter.mp h).1) (fun d h => (mem_filter.mp h).2)
    _ = _ := by
      unfold I
      rw [← sum_mul, ← mul_sum, mass _ _ ha', single_dp a ha]
      ring

theorem sharp_layer {s : Finset ℕ} {l j n : ℕ} (hn : 0 < n) (hk : 3*n < 10^(l+j+2))
    (hd : ∀ d ∈ s, d ∣ n) (hs : ∀ d ∈ s, 10^l ≤ d ∧ d < 10^(l+1)) :
    9^2 * (∑ d ∈ s, digProd d) ≤ 7038 * 5^j * 9^l := by
  have hl : 0 < 10^j := by positivity
  have hmap : ∀ d ∈ s, slot d j l / 100 / 10^j ∈ Ico 1 10 := by
    intro d h
    have b := slot_bounds j (hs d h).1 (hs d h).2
    rw [pow_succ' 10 j] at b
    rw [mem_Ico, Nat.le_div_iff_mul_le hl, Nat.div_lt_iff_lt_mul hl, one_mul]
    exact b
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 9^j)
  calc
    _ = (∑ d ∈ s, digProd d) * 9^(j+2) := by ring
    _ ≤ ∑ a ∈ Ico 1 10, (a * cap (boost a) 100) * (45^j * 9^l) := by
      rw [← sum_fiberwise_of_maps_to hmap digProd, sum_mul]
      exact sum_le_sum fun a ha => sharp_sector ha hn hk
        (fun d h => hd d (mem_filter.mp h).1) (fun d h => (mem_filter.mp h).2)
    _ = _ := by
      rw [← sum_mul, boost_cost, show 45^j = 5^j*9^j by rw [← mul_pow]; rfl]
      ring
theorem sharp_below (l j n : ℕ) (hn : 0 < n) (hk : 3*n < 10^(l+j+1))
    (s : Finset ℕ) (hd : ∀ d ∈ s, d ∣ n) (hs : ∀ d ∈ s, d < 10^l) :
    324 * (∑ d ∈ s, digProd d) ≤ 7038 * 5^j * 9^l := by
  induction l generalizing j s with
  | zero =>
    have : s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i h
      have := Nat.pos_of_dvd_of_pos (hd i h) hn
      have hi := hs i h
      simp at hi
      omega
    simp [this]
  | succ l ih =>
    have upper := sharp_layer (l:=l) (j:=j) (s := s.filter (fun d => ¬d < 10^l)) hn
      (by rwa [show l+j+2 = l+1+j+1 by omega])
      (fun d h => hd d (mem_filter.mp h).1)
      (fun d h => ⟨le_of_not_gt (mem_filter.mp h).2,hs d (mem_filter.mp h).1⟩)
    have lower := ih (j+1) (by rwa [show l+(j+1)+1 = l+1+j+1 by omega])
      (s.filter (fun d => d < 10^l)) (fun d h => hd d (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2)
    rw [← sum_filter_add_sum_filter_not s (fun d => d < 10^l) digProd, pow_succ]
    rw [pow_succ] at lower
    linarith only [lower, upper]

end RecordPacking

namespace RecordPacking
open Finset OMA.S_oeis_a397260
-- The candidate divisor sets follow the lower bounds described in the A397260 desk notes.
-- All computations here use the registered digProd, including digProd 0 = 1.

theorem nines (c t : ℕ) (hc : 0<c) :
    digProd (c*10^t - 1) = digProd (c-1)*9^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have b : 0 < c*10^t := by positivity
    rw [pow_succ, ← mul_assoc]
    have aux (u : ℕ) (hu : 0 < u) :
        digProd (u*10-1) = 9 * digProd (u-1) := by
      by_cases h : u = 1
      · subst u; decide
      rw [show u*10-1 = (u-1)*10+9 by omega, digProd_append (by omega) (by decide)]
    rw [aux _ b, ih, pow_succ]
    ring

theorem last_one (c t d : ℕ) (hc : 0 < c) (hd : 0 < d) (hu : d < 10) :
    digProd ((c*10^t-1)*10 + d) = d * digProd (c-1) * 9^t := by
  rw [mul_assoc, ← nines c t hc]
  by_cases h : c*10^t-1 = 0
  · rw [h,zero_mul,zero_add,single_dp d (mem_Ico.mpr ⟨hd,hu⟩)]
    simp [digProd]
  exact digProd_append (by omega) hu

theorem subscore (n : ℕ) (hn : 0<n) (s : Finset ℕ) (hs : ∀ d ∈ s, d ∣ n) :
    (∑ d ∈ s, digProd d) ≤ A n := by
  exact sum_le_sum_of_subset_of_nonneg (fun d h => Nat.mem_divisors.mpr ⟨hs d h,hn.ne'⟩)
    (fun _ _ _ => Nat.zero_le _)

/-- Two divisors contribute 27 + 56. -/
theorem lower_eight (t : ℕ) : 83 * 9^t ≤ A (8*10^(t+1)-2) := by
  have ht : 0 < 10^t := by positivity
  let x := 40*10^t - 1
  have hx : 0 < x := by unfold x; omega
  rw [show 8*10^(t+1)-2 = 2*x by unfold x; simp only [pow_succ]; omega]
  have b := subscore (2*x) (by omega) {x,2*x} (by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact ⟨2,by omega⟩
    · exact ⟨1,by omega⟩
    )
  have d1 : digProd (x) = 27 * 9^t := by
    rw [show x = (4*10^t-1)*10+9 by unfold x; omega,
      last_one _ _ _ (by decide) (by decide) (by decide),
      show digProd (4-1) = 3 by decide]
  have d2 : digProd (2*x) = 56 * 9^t := by
    rw [show 2*x = (8*10^t-1)*10+8 by unfold x; omega,
      last_one _ _ _ (by decide) (by decide) (by decide),
      show digProd (8-1) = 7 by decide]
  rw [sum_insert (by simp only [mem_singleton]; omega),sum_singleton,
    d1,d2] at b
  omega

/-- Three divisors contribute 27 + 56 + 30. -/
theorem lower_sixteen (t : ℕ) : 113 * 9^t ≤ A (16*10^(t+1)-4) := by
  have ht : 0 < 10^t := by positivity
  let x := 40*10^t - 1
  have hx : 0 < x := by unfold x; omega
  rw [show 16*10^(t+1)-4 = 4*x by unfold x; simp only [pow_succ]; omega]
  have b := subscore (4*x) (by omega) {x,2*x,4*x} (by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl
    · exact ⟨4,by omega⟩
    · exact ⟨2,by omega⟩
    · exact ⟨1,by omega⟩
    )
  have d1 : digProd (x) = 27 * 9^t := by
    rw [show x = (4*10^t-1)*10+9 by unfold x; omega,
      last_one _ _ _ (by decide) (by decide) (by decide),
      show digProd (4-1) = 3 by decide]
  have d2 : digProd (2*x) = 56 * 9^t := by
    rw [show 2*x = (8*10^t-1)*10+8 by unfold x; omega,
      last_one _ _ _ (by decide) (by decide) (by decide),
      show digProd (8-1) = 7 by decide]
  have d4 : digProd (4*x) = 30 * 9^t := by
    rw [show 4*x = (16*10^t-1)*10+6 by unfold x; omega,
      last_one _ _ _ (by decide) (by decide) (by decide),
      show digProd (16-1) = 5 by decide]
  rw [sum_insert (by simp only [mem_insert,mem_singleton]; omega),
    sum_insert (by simp only [mem_singleton]; omega),sum_singleton,
    d1,d2,d4] at b
  omega

/-- Three divisors contribute 8 + 32 + 54. -/
theorem lower_four (t : ℕ) : 94 * 9^t ≤ A (10^(t+2)-4) := by
  have ht : 0 < 10^t := by positivity
  let x := 25*10^t - 1
  have hx : 0 < x := by unfold x; omega
  rw [show 10^(t+2)-4 = 4*x by unfold x; simp only [pow_succ]; omega]
  have b := subscore (4*x) (by omega) {x,2*x,4*x} (by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl
    · exact ⟨4,by omega⟩
    · exact ⟨2,by omega⟩
    · exact ⟨1,by omega⟩
    )
  have d1 : digProd x = 8 * 9^t := by
    unfold x
    rw [nines _ _ (by decide), show digProd (25-1) = 8 by decide]
  have d2 : digProd (2*x) = 32 * 9^t := by
    rw [show 2*x = (5*10^t-1)*10+8 by unfold x; omega,
      last_one _ _ _ (by decide) (by decide) (by decide),
      show digProd (5-1) = 4 by decide]
  have d4 : digProd (4*x) = 54 * 9^t := by
    rw [show 4*x = (10*10^t-1)*10+6 by unfold x; omega,
      last_one _ _ _ (by decide) (by decide) (by decide),
      show digProd (10-1) = 9 by decide]
  rw [sum_insert (by simp only [mem_insert,mem_singleton]; omega),
    sum_insert (by simp only [mem_singleton]; omega),sum_singleton,
    d1,d2,d4] at b
  omega

/-- Two divisors contribute 4 + 8. -/
theorem lower_two (t : ℕ) : 12 * 9^t ≤ A (10^(t+1)-2) := by
  have ht : 0 < 10^t := by positivity
  let x := 5*10^t - 1
  have hx : 0 < x := by unfold x; omega
  rw [show 10^(t+1)-2 = 2*x by unfold x; simp only [pow_succ]; omega]
  have b := subscore (2*x) (by omega) {x,2*x} (by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact ⟨2,by omega⟩
    · exact ⟨1,by omega⟩
    )
  have d1 : digProd x = 4 * 9^t := by
    unfold x
    rw [nines _ _ (by decide), show digProd (5-1) = 4 by decide]
  have d2 : digProd (2*x) = 8 * 9^t := by
    rw [show 2*x = (1*10^t-1)*10+8 by unfold x; omega,
      last_one _ _ _ (by decide) (by decide) (by decide),
      show digProd (1-1) = 1 by decide]
  rw [sum_insert (by simp only [mem_singleton]; omega),sum_singleton,
    d1,d2] at b
  omega

/-- Six divisors contribute 36 + 72 + 28 + 54 + 72 + 320. -/
theorem lower_six (t : ℕ) : 582 * 9^t ≤ A (6*10^(t+2)-12) := by
  have ht : 0 < 10^t := by positivity
  let x := 50*10^t - 1
  have hx : 0 < x := by unfold x; omega
  rw [show 6*10^(t+2)-12 = 12*x by unfold x; simp only [pow_succ]; omega]
  have b := subscore (12*x) (by omega) {x,2*x,3*x,4*x,6*x,12*x} (by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨12,by omega⟩
    · exact ⟨6,by omega⟩
    · exact ⟨4,by omega⟩
    · exact ⟨3,by omega⟩
    · exact ⟨2,by omega⟩
    · exact ⟨1,by omega⟩
    )
  have d1 : digProd (x) = 36 * 9^t := by
    rw [show x = (5*10^t-1)*10+9 by unfold x; omega,
      last_one _ _ _ (by decide) (by decide) (by decide),
      show digProd (5-1) = 4 by decide]
  have d2 : digProd (2*x) = 72 * 9^t := by
    rw [show 2*x = (10*10^t-1)*10+8 by unfold x; omega,
      last_one _ _ _ (by decide) (by decide) (by decide),
      show digProd (10-1) = 9 by decide]
  have d3 : digProd (3*x) = 28 * 9^t := by
    rw [show 3*x = (15*10^t-1)*10+7 by unfold x; omega,
      last_one _ _ _ (by decide) (by decide) (by decide),
      show digProd (15-1) = 4 by decide]
  have d4 : digProd (4*x) = 54 * 9^t := by
    rw [show 4*x = (20*10^t-1)*10+6 by unfold x; omega,
      last_one _ _ _ (by decide) (by decide) (by decide),
      show digProd (20-1) = 9 by decide]
  have d6 : digProd (6*x) = 72 * 9^t := by
    rw [show 6*x = (30*10^t-1)*10+4 by unfold x; omega,
      last_one _ _ _ (by decide) (by decide) (by decide),
      show digProd (30-1) = 18 by decide]
  have d12 : digProd (12*x) = 320 * 9^t := by
    rw [show 12*x = (6*10^t-1)*100+88 by unfold x; omega,
      two _ _ (by omega) (by decide), nines 6 t (by decide), show wt 88 = 64 by decide,
      show digProd (6-1) = 5 by decide]
    ring
  rw [sum_insert (by simp only [mem_insert,mem_singleton]; omega),
    sum_insert (by simp only [mem_insert,mem_singleton]; omega),
    sum_insert (by simp only [mem_insert,mem_singleton]; omega),
    sum_insert (by simp only [mem_insert,mem_singleton]; omega),
    sum_insert (by simp only [mem_singleton]; omega),sum_singleton,
    d1,d2,d3,d4,d6,d12] at b
  omega

end RecordPacking

namespace RecordPacking
open Finset OMA.S_oeis_a397260

theorem first_digit {n a l : ℕ} (ha : 1 < a) (hu : a ≤ 10) (hk : n < a*10^l) :
    digProd n ≤ (a-1)*9^l := by
  have h := (Nat.div_lt_iff_lt_mul (by positivity : 0 < (10:ℕ)^l)).mpr hk
  apply (digProd_suffix_bound n l).trans
  apply Nat.mul_le_mul_right
  by_cases b : n/10^l = 0
  · rw [b, show digProd 0 = 1 by decide]
    omega
  rw [single_dp _ (mem_Ico.mpr ⟨Nat.pos_of_ne_zero b, lt_of_lt_of_le h hu⟩)]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem base_records : IsRecord 6 ∧ IsRecord 12 ∧ IsRecord 48 := by
  have u : (∀ m ∈ Ico 1 6, A m < A 6) ∧ (∀ m ∈ Ico 1 12, A m < A 12) ∧
      (∀ m ∈ Ico 1 48, A m < A 48) := by decide +kernel
  exact ⟨⟨by decide, fun m hm h => u.1 m (mem_Ico.mpr ⟨hm,h⟩)⟩,
    ⟨by decide, fun m hm h => u.2.1 m (mem_Ico.mpr ⟨hm,h⟩)⟩,
    ⟨by decide, fun m hm h => u.2.2 m (mem_Ico.mpr ⟨hm,h⟩)⟩⟩
end RecordPacking

namespace RecordPacking
open Finset OMA.S_oeis_a397260

/-- Proper divisors d with 1 < n/d < B. -/
def residual (n B : ℕ) :=
  ∑ d ∈ n.divisors.filter (fun d => d < n ∧ n < d*B), digProd d

theorem split_score (n B : ℕ) (hn : 0 < n) (hb : 1 < B) :
    A n = digProd n + residual n B +
      ∑ d ∈ n.divisors.filter (fun d => d*B ≤ n), digProd d := by
  have h : n < n*B := by simpa using Nat.mul_lt_mul_of_pos_left hb hn
  have hm : n ∈ n.divisors.filter (fun d => n < d*B) :=
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩,h⟩
  have he : (n.divisors.filter (fun d => n < d*B)).erase n =
      n.divisors.filter (fun d => d < n ∧ n < d*B) := by
    ext d
    simp only [mem_erase,mem_filter]
    have hd : d ∈ n.divisors → d ≤ n := fun h => Nat.le_of_dvd hn (Nat.mem_divisors.mp h).1
    grind
  unfold A residual
  rw [← sum_filter_add_sum_filter_not n.divisors (fun d => n < d*B) digProd,
    ← sum_erase_add _ _ hm, he, add_comm _ (digProd n)]
  simp only [not_lt]

theorem tail {n k : ℕ} (hn : 0 < n) (hk : n < 10^k) :
    100 * A n ≤ 100 * (digProd n + residual n 10000000) + 10 * 9^k := by
  rw [split_score n 10000000 hn (by decide)]
  let s := n.divisors.filter (fun d => d*10000000 ≤ n)
  have hd : ∀ d ∈ s, d ∣ n := fun _ h => (Nat.mem_divisors.mp (mem_filter.mp h).1).1
  suffices b : 100 * (∑ d ∈ s, digProd d) ≤ 10 * 9^k by
    unfold s at b
    omega
  by_cases h : k < 7
  · have b : 10^k ≤ 10000000 := by
      have u : (10:ℕ)^k ≤ 10^7 := Nat.pow_le_pow_right (by decide) h.le
      omega
    have hs : s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd'
      have e := (mem_filter.mp hd').2
      have := Nat.pos_of_dvd_of_pos (hd d hd') hn
      omega
    simp [hs]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [Nat.add_comm 7, pow_add] at hk ⊢
  have hs : ∀ d ∈ s, d < 10^l := by
    intro d hd'
    have e := (mem_filter.mp hd').2
    omega
  have b := below l 6 n hn (by rw [show l+6+1=l+7 by omega,pow_add]; exact hk) s hd hs
  norm_num at b ⊢
  omega

theorem double_tail {n k : ℕ} (hn : 0 < n) (hk : n < 2*10^k) :
    100 * A n ≤ 100 * (digProd n + residual n 20000000) + 36 * 9^k := by
  rw [split_score n 20000000 hn (by decide)]
  let s := n.divisors.filter (fun d => d*20000000 ≤ n)
  have hd : ∀ d ∈ s, d ∣ n := fun _ h => (Nat.mem_divisors.mp (mem_filter.mp h).1).1
  suffices b : 100 * (∑ d ∈ s, digProd d) ≤ 36 * 9^k by
    unfold s at b
    omega
  by_cases h : k < 7
  · have b : 2*10^k ≤ 20000000 := by
      have u : (10:ℕ)^k ≤ 10^7 := Nat.pow_le_pow_right (by decide) h.le
      omega
    have hs : s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd'
      have e := (mem_filter.mp hd').2
      have := Nat.pos_of_dvd_of_pos (hd d hd') hn
      omega
    simp [hs]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [Nat.add_comm 7, pow_add] at hk ⊢
  have hs : ∀ d ∈ s, d < 10^l := by
    intro d hd'
    have e := (mem_filter.mp hd').2
    omega
  have b := sharp_below l 7 n hn (by rw [pow_succ (10:ℕ) (l+7),pow_add]; omega) s hd hs
  norm_num at b ⊢
  omega
end RecordPacking

namespace RecordPacking
open Finset OMA.S_oeis_a397260

/-- A necessary condition on an earlier index to obstruct the proposed record. -/
def Critical (m l b r : ℕ) : Prop := 10^l ≤ m ∧ r*9^l < 100 * residual m b

/-- Compare only with earlier indices passing the two necessary conditions. -/
def LocalTest (n l b r : ℕ) : Prop :=
  ∀ m, 0 < m → m < n → Critical m l b r → A m < A n

theorem filter_iff {n l b r : ℕ} (h : 0 < n)
    (necessary : ∀ m, 0 < m → m < n → A n ≤ A m → Critical m l b r) :
    IsRecord n ↔ LocalTest n l b r := by
  refine ⟨fun p m hm he _ => p.2 m hm he, fun t => ⟨h,fun m hm he => ?_⟩⟩
  by_contra! bad
  exact not_lt_of_ge bad (t m hm he (necessary m hm he bad))

theorem eight_iff (t : ℕ) : IsRecord (8*10^(t+1)-2) ↔
    LocalTest (8*10^(t+1)-2) (t+1) 10000000 132 := by
  have ht : 0 < (10:ℕ)^t := by positivity
  have hp : 0 < (9:ℕ)^t := by positivity
  apply filter_iff (by simp only [pow_succ]; omega)
  intro m hm he bad
  have h := (lower_eight t).trans bad
  constructor
  · by_contra! b
    have v := global_bound hm b
    simp only [pow_succ] at v
    omega
  · have hf := first_digit (l:=t+1) (n:=m) (a:=8) (by decide) (by decide)
      (by simp only [pow_succ] at he ⊢; omega)
    have v := tail (k:=t+1+1) hm (by simp only [pow_succ] at he ⊢; omega)
    simp only [pow_succ] at hf v ⊢
    omega

theorem sixteen_iff (t : ℕ) : IsRecord (16*10^(t+1)-4) ↔
    LocalTest (16*10^(t+1)-4) (t+1) 20000000 31 := by
  have ht : 0 < (10:ℕ)^t := by positivity
  have hp : 0 < (9:ℕ)^t := by positivity
  apply filter_iff (by simp only [pow_succ]; omega)
  intro m hm he bad
  have h := (lower_sixteen t).trans bad
  constructor
  · by_contra! b
    have v := global_bound hm b
    simp only [pow_succ] at v
    omega
  · have hf := first_digit (l:=t+2) (n:=m) (a:=2) (by decide) (by decide)
      (by simp only [pow_succ] at he ⊢; omega)
    have v := double_tail (k:=t+2) hm (by simp only [pow_succ] at he ⊢; omega)
    simp only [pow_succ] at hf v ⊢
    omega

theorem four_iff (t : ℕ) : IsRecord (10^(t+2)-4) ↔
    LocalTest (10^(t+2)-4) (t+1) 10000000 54 := by
  have ht : 0 < (10:ℕ)^t := by positivity
  have hp : 0 < (9:ℕ)^t := by positivity
  apply filter_iff (by simp only [pow_succ]; omega)
  intro m hm he bad
  have h := (lower_four t).trans bad
  constructor
  · by_contra! b
    have v := global_bound hm b
    simp only [pow_succ] at v
    omega
  · have hf := first_digit (l:=t+1) (n:=m) (a:=10) (by decide) (by decide)
      (by simp only [pow_succ] at he ⊢; omega)
    have v := tail (k:=t+1+1) hm (by simp only [pow_succ] at he ⊢; omega)
    simp only [pow_succ] at hf v ⊢
    omega

theorem six_iff (t : ℕ) : IsRecord (6*10^(t+2)-12) ↔
    LocalTest (6*10^(t+2)-12) (t+2) 10000000 128 := by
  have ht : 0 < (10:ℕ)^t := by positivity
  have hp : 0 < (9:ℕ)^t := by positivity
  apply filter_iff (by simp only [pow_succ]; omega)
  intro m hm he bad
  have h := (lower_six t).trans bad
  constructor
  · by_contra! b
    have v := global_bound hm b
    simp only [pow_succ] at v
    omega
  · have hf := first_digit (l:=t+2) (n:=m) (a:=6) (by decide) (by decide)
      (by simp only [pow_succ] at he ⊢; omega)
    have v := tail (k:=t+2+1) hm (by simp only [pow_succ] at he ⊢; omega)
    simp only [pow_succ] at hf v ⊢
    omega

theorem two_iff (t : ℕ) : IsRecord (10^(t+1)-2) ↔
    LocalTest (10^(t+1)-2) (t) 10000000 209 := by
  have ht : 0 < (10:ℕ)^t := by positivity
  have hp : 0 < (9:ℕ)^t := by positivity
  apply filter_iff (by simp only [pow_succ]; omega)
  intro m hm he bad
  have h := (lower_two t).trans bad
  constructor
  · by_contra! b
    have v := global_bound hm b
    omega
  · have hf := first_digit (l:=t) (n:=m) (a:=10) (by decide) (by decide)
      (by simp only [pow_succ] at he ⊢; omega)
    have v := tail (k:=t+1) hm (by simp only [pow_succ] at he ⊢; omega)
    simp only [pow_succ] at hf v ⊢
    omega

def Target : Prop :=
    (∀ k : ℕ, IsRecord (8 * 10 ^ k - 2)) ∧
    (∀ k : ℕ, IsRecord (16 * 10 ^ k - 4)) ∧
    (∀ k : ℕ, 1 ≤ k → IsRecord (10 ^ k - 4)) ∧
    (∀ k : ℕ, 1 ≤ k → IsRecord (6 * 10 ^ k - 12)) ∧
    (∀ k : ℕ, 4 < k → IsRecord (10 ^ k - 2))

def Remaining : Prop :=
    (∀ t, LocalTest (8*10^(t+1)-2) (t+1) 10000000 132) ∧
    (∀ t, LocalTest (16*10^(t+1)-4) (t+1) 20000000 31) ∧
    (∀ t, LocalTest (10^(t+2)-4) (t+1) 10000000 54) ∧
    (∀ t, LocalTest (6*10^(t+2)-12) (t+2) 10000000 128) ∧
    (∀ t, 4 ≤ t → LocalTest (10^(t+1)-2) t 10000000 209)

theorem target_iff : Target ↔ Remaining := by
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨fun t => (eight_iff t).mp (a _), fun t => (sixteen_iff t).mp (b _),
      fun t => (four_iff t).mp (c _ (by omega)), fun t => (six_iff t).mp (d _ (by omega)),
      fun t ht => (two_iff t).mp (e _ (by omega))⟩
  rintro ⟨a,b,c,d,e⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro (_|t)
    · exact base_records.1
    exact (eight_iff t).mpr (a t)
  · rintro (_|t)
    · exact base_records.2.1
    exact (sixteen_iff t).mpr (b t)
  · rintro (_|(_|t)) h
    · omega
    · exact base_records.1
    exact (four_iff t).mpr (c t)
  · rintro (_|(_|t)) h
    · omega
    · exact base_records.2.2
    exact (six_iff t).mpr (d t)
  · rintro (_|t) h
    · omega
    exact (two_iff t).mpr (e t (by omega))

end RecordPacking

namespace RecordPacking
open Finset OMA.S_oeis_a397260

/-- Number of decimal digits different from nine. -/
def defects (d : ℕ) := ((Nat.digits 10 d).filter (fun a => a != 9)).length

def Sparse (d : ℕ) := 0 < digProd d ∧ defects d < 50

def Witness (m b : ℕ) := ∃ d ∈ m.divisors, m < d*b ∧ Sparse d

theorem penalty {k n : ℕ} (hk : n < 10^k) :
    9^defects n * digProd n ≤ 8^defects n * 9^k := by
  induction k generalizing n with
  | zero =>
    have : n=0 := by simpa using hk
    subst n
    decide
  | succ k ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [defects, digProd]
      have e : 0 < (9:ℕ)^(k+1) := by positivity
      exact e
    have e := ih (n := n/10) ((Nat.div_lt_iff_lt_mul (by decide)).mpr
      (by rwa [← pow_succ]))
    unfold digProd defects at e ⊢
    rw [Nat.digits_def' (by decide : 1<10) (Nat.pos_of_ne_zero hn),
      List.prod_cons, List.filter_cons, pow_succ 9 k]
    by_cases d : n % 10 = 9
    · simp only [d, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      linarith only [e]
    · simp only [bne_iff_ne.mpr d, ↓reduceIte, List.length_cons, pow_succ]
      have h : n % 10 ≤ 8 := by omega
      have h' := Nat.mul_le_mul_left ((9:ℕ) ^ (((Nat.digits 10 (n / 10)).filter
        (fun a => a != 9)).length) * (Nat.digits 10 (n / 10)).prod) h
      linarith only [e,h']

theorem nonsparse_bound {k n : ℕ} (hk : n < 10^k) (hm : ¬ Sparse n) :
    350 * digProd n ≤ 9^k := by
  by_cases h : 0 < digProd n
  · have b : 50 ≤ defects n := le_of_not_gt (fun s => hm ⟨h,s⟩)
    have lim : ∀ i : ℕ, 50 ≤ i → 350 * 8^i ≤ 9^i := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => decide
      | succ i _ ih => rw [pow_succ, pow_succ]; omega
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (8:ℕ)^defects n)
    rw [← mul_assoc, mul_comm _ 350]
    exact (Nat.mul_le_mul_right _ (lim _ b)).trans (penalty hk)
  rw [Nat.eq_zero_of_not_pos h, mul_zero]
  exact Nat.zero_le _

theorem nonsparse_shift {d k j : ℕ} (hd : 0 < d) (hs : d*10^j < 10^k) (hm : ¬ Sparse d) :
    350 * digProd d * 9^j ≤ 9^k := by
  have b : j ≤ k := by
    by_contra! h
    have v : (10:ℕ)^k ≤ 10^j := Nat.pow_le_pow_right (by decide) h.le
    exact (v.trans (Nat.le_mul_of_pos_left _ hd)).not_gt hs
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le b
  rw [Nat.add_comm j, pow_add] at hs ⊢
  have := nonsparse_bound ((Nat.mul_lt_mul_right (by positivity : 0 < (10:ℕ)^j)).mp hs) hm
  exact Nat.mul_le_mul_right _ this

theorem cofactor_count {m b : ℕ} {s : Finset ℕ} (hm : 0 < m)
    (hd : ∀ d ∈ s, d ∣ m) (hs : ∀ d ∈ s, m < d*b) : s.card ≤ b := by
  let q := fun d => m/d
  have he (d : ℕ) (h : d ∈ s) : d * q d = m := Nat.mul_div_cancel' (hd d h)
  have pos (d : ℕ) (h : d ∈ s) : 0 < q d :=
    Nat.div_pos (Nat.le_of_dvd hm (hd d h)) (Nat.pos_of_dvd_of_pos (hd d h) hm)
  have inj : Set.InjOn q ↑s := by
    intro d h e g eq
    exact Nat.eq_of_mul_eq_mul_right (pos e g) (by rw [← eq,he d h,eq,he e g])
  have sub : s.image q ⊆ range b := by
    intro i hi
    obtain ⟨d,h,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.pos_of_dvd_of_pos (hd d h) hm)).mpr
      (by rw [mul_comm]; exact hs d h))
  simpa only [card_image_of_injOn inj,card_range] using card_le_card sub

end RecordPacking

namespace RecordPacking
open Finset OMA.S_oeis_a397260

theorem blocks {m c k : ℕ} (hm : 0 < m) (hc : 0 < c) (h₁ : c ≤ 2) (h₂ : m < c*10^k)
    (j : ℕ) (hj : j ≤ 7) (s : Finset ℕ) (hd : ∀ d ∈ s, d ∣ m)
    (hb : ∀ d ∈ s, m < d*(c*10^j)) (hw : ∀ d ∈ s, ¬ Sparse d) :
    350 * (∑ d ∈ s, digProd d) ≤ (9+20*j)*c*9^k := by
  induction j generalizing s with
  | zero =>
    have hcard : s.card ≤ c := by simpa using cofactor_count hm hd hb
    rw [mul_sum]
    calc
      _ ≤ ∑ _d ∈ s, 9^(k+1) := by
        apply sum_le_sum
        intro d h
        have h' := (Nat.le_of_dvd hm (hd d h)).trans_lt h₂
        have h'' := Nat.mul_le_mul_right (10^k) h₁
        exact nonsparse_bound (by rw [pow_succ]; omega) (hw d h)
      _ = s.card * 9^(k+1) := by simp
      _ ≤ c * 9^(k+1) := Nat.mul_le_mul_right _ hcard
      _ = _ := by ring
  | succ j ih =>
    let p := fun d : ℕ => m < d*(c*10^j)
    have h := ih (by omega) (s.filter p) (fun d h => hd d (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2) (fun d h => hw d (mem_filter.mp h).1)
    let u := s.filter (fun d => ¬ p d)
    have count : u.card ≤ c*10^(j+1) := cofactor_count hm
      (fun d h => hd d (mem_filter.mp h).1) (fun d h => hb d (mem_filter.mp h).1)
    have small (d : ℕ) (h : d ∈ u) : 350 * digProd d * 9^j ≤ 9^k := by
      have a := le_of_not_gt (mem_filter.mp h).2
      have b : d*10^j < 10^k := by
        apply (Nat.mul_lt_mul_left hc).mp
        rw [show c*(d*10^j) = d*(c*10^j) by ring]
        exact a.trans_lt h₂
      exact nonsparse_shift (Nat.pos_of_dvd_of_pos (hd d (mem_filter.mp h).1) hm) b
        (hw d (mem_filter.mp h).1)
    have newPart : 350 * (∑ d ∈ u, digProd d) ≤ 20*c*9^k := by
      apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (9:ℕ)^j)
      rw [mul_sum, sum_mul]
      have aux : ∀ x ∈ range 7, (10:ℕ)^x ≤ 2*9^x := by decide
      calc
        _ ≤ ∑ _d ∈ u, 9^k := sum_le_sum small
        _ = u.card * 9^k := by simp
        _ ≤ c*10^(j+1)*9^k := Nat.mul_le_mul_right _ count
        _ = 10*c*9^k*10^j := by ring
        _ ≤ 10*c*9^k*(2*9^j) := Nat.mul_le_mul_left _ (aux j (mem_range.mpr hj))
        _ = _ := by ring
    rw [← sum_filter_add_sum_filter_not s p digProd]
    unfold u at newPart
    linarith only [h,newPart]

end RecordPacking

namespace RecordPacking
open Finset OMA.S_oeis_a397260

theorem no_witness {m k c : ℕ} (hm : 0 < m) (hc : 0 < c) (hl : c ≤ 2)
    (hk : m < c*10^k) (hw : ¬ Witness m (c*10^7)) :
    350 * (digProd m + residual m (c*10^7)) ≤ 149*c*9^k := by
  have hh : 1 < c*10^7 := by omega
  have v := blocks hm hc hl hk 7 le_rfl (m.divisors.filter (fun d => m < d*(c*10^7)))
    (fun _ h => (Nat.mem_divisors.mp (mem_filter.mp h).1).1) (fun _ h => (mem_filter.mp h).2)
    (fun d h g => hw ⟨d,(mem_filter.mp h).1,(mem_filter.mp h).2,g⟩)
  have eq := split_score m (c*10^7) hm hh
  unfold A at eq
  rw [← sum_filter_add_sum_filter_not m.divisors (fun d => m < d*(c*10^7)) digProd] at eq
  simp only [not_lt] at eq
  rw [add_right_cancel eq] at v
  exact v

theorem witness_one {m k : ℕ} (hm : 0 < m) (hk : m < 10^k) (h : 3 * 9^k ≤ 5 * A m) :
    Witness m 10000000 := by
  by_contra hw
  have a := no_witness (c:=1) (k:=k) hm (by decide) (by decide) (by simpa using hk) hw
  have b := tail hm hk
  have hp : 0 < (9:ℕ)^k := by positivity
  norm_num at a
  omega

theorem witness_two {m k : ℕ} (hm : 0 < m) (hk : m < 2*10^k) (h : 5 * 9^k ≤ 4 * A m) :
    Witness m 20000000 := by
  by_contra hw
  have a := no_witness (c:=2) hm (by decide) (by decide) hk hw
  have b := double_tail hm hk
  have hp : 0 < (9:ℕ)^k := by positivity
  norm_num at a
  omega

def ShortTest (n l b r : ℕ) : Prop :=
  ∀ m, 0 < m → m < n → Critical m l b r → Witness m b → A m < A n

theorem strengthen {n l b r : ℕ}
    (h : IsRecord n ↔ LocalTest n l b r)
    (hw : ∀ m, 0 < m → m < n → A n ≤ A m → Witness m b) :
    IsRecord n ↔ ShortTest n l b r := by
  rw [h]
  exact ⟨fun p m hm he hc _ => p m hm he hc, fun p m hm he hc =>
    lt_of_not_ge fun hn => not_lt_of_ge hn (p m hm he hc (hw m hm he hn))⟩

theorem eight_short (t : ℕ) : IsRecord (8*10^(t+1)-2) ↔
    ShortTest (8*10^(t+1)-2) (t+1) 10000000 132 := by
  apply strengthen (eight_iff t)
  intro m hm he bad
  have b := (lower_eight t).trans bad
  apply witness_one (k:=t+1+1) hm
  · simp only [pow_succ] at he ⊢
    omega
  simp only [pow_succ]
  omega

theorem sixteen_short (t : ℕ) : IsRecord (16*10^(t+1)-4) ↔
    ShortTest (16*10^(t+1)-4) (t+1) 20000000 31 := by
  apply strengthen (sixteen_iff t)
  intro m hm he bad
  have b := (lower_sixteen t).trans bad
  apply witness_two (k:=t+1+1) hm
  · simp only [pow_succ] at he ⊢
    omega
  simp only [pow_succ]
  omega

theorem four_short (t : ℕ) : IsRecord (10^(t+2)-4) ↔
    ShortTest (10^(t+2)-4) (t+1) 10000000 54 := by
  apply strengthen (four_iff t)
  intro m hm he bad
  have b := (lower_four t).trans bad
  apply witness_one (k:=t+1+1) hm
  · simp only [pow_succ] at he ⊢
    omega
  simp only [pow_succ]
  omega

theorem six_short (t : ℕ) : IsRecord (6*10^(t+2)-12) ↔
    ShortTest (6*10^(t+2)-12) (t+2) 10000000 128 := by
  apply strengthen (six_iff t)
  intro m hm he bad
  have b := (lower_six t).trans bad
  apply witness_one (k:=t+2+1) hm
  · simp only [pow_succ] at he ⊢
    omega
  simp only [pow_succ]
  omega

theorem two_short (t : ℕ) : IsRecord (10^(t+1)-2) ↔
    ShortTest (10^(t+1)-2) (t) 10000000 209 := by
  apply strengthen (two_iff t)
  intro m hm he bad
  have b := (lower_two t).trans bad
  apply witness_one (k:=t+1) hm
  · simp only [pow_succ] at he ⊢
    omega
  simp only [pow_succ]
  omega

def SparseRemaining : Prop :=
    (∀ t, ShortTest (8*10^(t+1)-2) (t+1) 10000000 132) ∧
    (∀ t, ShortTest (16*10^(t+1)-4) (t+1) 20000000 31) ∧
    (∀ t, ShortTest (10^(t+2)-4) (t+1) 10000000 54) ∧
    (∀ t, ShortTest (6*10^(t+2)-12) (t+2) 10000000 128) ∧
    (∀ t, 4 ≤ t → ShortTest (10^(t+1)-2) t 10000000 209)

theorem sparse_iff : Target ↔ SparseRemaining := by
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨fun t => (eight_short t).mp (a _), fun t => (sixteen_short t).mp (b _),
      fun t => (four_short t).mp (c _ (by omega)), fun t => (six_short t).mp (d _ (by omega)),
      fun t ht => (two_short t).mp (e _ (by omega))⟩
  rintro ⟨a,b,c,d,e⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro (_|t)
    · exact base_records.1
    exact (eight_short t).mpr (a t)
  · rintro (_|t)
    · exact base_records.2.1
    exact (sixteen_short t).mpr (b t)
  · rintro (_|(_|t)) h
    · omega
    · exact base_records.1
    exact (four_short t).mpr (c t)
  · rintro (_|(_|t)) h
    · omega
    · exact base_records.2.2
    exact (six_short t).mpr (d t)
  · rintro (_|t) h
    · omega
    exact (two_short t).mpr (e t (by omega))

end RecordPacking
