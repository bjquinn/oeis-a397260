import DecimalLimits

namespace RecordPacking.Inner
open Finset OMA.S_oeis_a397260
open RecordPacking.Short

/-- Bound the cost of the discarded digits separately. -/
theorem crop (s d y : ℕ) : chunk (d+s) y ≤ 9^d * chunk s y := by
  induction s generalizing y with
  | zero =>
    simp only [Nat.add_zero, chunk, mul_one]
    induction d generalizing y with
    | zero => exact le_rfl
    | succ d ih =>
      rw [chunk,pow_succ]
      exact Nat.mul_le_mul (ih _) (by omega)
  | succ s ih =>
    simp only [chunk,← mul_assoc]
    exact Nat.mul_le_mul_right _ (ih _)

def shortWeight (s r a : ℕ) :=
  (range (10^s)).sup fun y => if a*y%10^s=r%10^s then chunk s y else 0

theorem trunc_bound {r q s : ℕ} (hs : s ≤ 3) :
    weights r (q%1000) ≤ 9^(3-s) * shortWeight s r (q%10^s) := by
  unfold weights
  apply Finset.sup_le
  intro y _
  split
  next h =>
    have hd : 10^s ∣ (1000:ℕ) := pow_dvd_pow 10 hs
    have good : q%10^s * (y%10^s) %10^s = r%10^s := by
      rw [Nat.mod_mul_mod,Nat.mul_mod_mod,← h,Nat.mod_mul_mod,Nat.mod_mod_of_dvd _ hd]
    have a := crop s (3-s) y
    rw [Nat.sub_add_cancel hs] at a
    refine a.trans (Nat.mul_le_mul_left _ ?_)
    unfold shortWeight
    refine le_trans ?_ (le_sup (mem_range.mpr (Nat.mod_lt y (by positivity : 0 < 10^s))))
    rw [if_pos good,chunk_mod]
  next => exact Nat.zero_le _

/-- One total for s=0, ten bins for s=1, one hundred bins for s=2. -/
def screen (S : Finset ℕ) (u : ℕ → ℕ) (s r : ℕ) :=
  ∑ a ∈ range (10^s),
    (∑ q ∈ S.filter (fun q => q%10^s=a), u q * 9^(3-s)) * shortWeight s r a

theorem screen_ok {S : Finset ℕ} {u : ℕ → ℕ} {s r : ℕ} (hs : s ≤ 3)
    (size : ∀ i < 1000, bins S u i ≤ 2^62) :
    charge S u (weights r) ≤ screen S u s r := by
  rw [charge_eq size (bounded r)]
  have maps : ∀ q ∈ S, q%10^s ∈ range (10^s) :=
    fun q _ => mem_range.mpr (Nat.mod_lt q (by positivity))
  rw [← sum_fiberwise_of_maps_to maps (fun q => u q * weights r (q%1000))]
  apply sum_le_sum
  intro a _
  rw [sum_mul]
  apply sum_le_sum
  intro q hq
  rw [mul_assoc,← (mem_filter.mp hq).2]
  exact Nat.mul_le_mul_left _ (trunc_bound hs)

/-- A later cutoff keeps the exact sum for previously priced cofactors.
Only newly introduced cofactors need to use the cheap upper estimate. -/
theorem screen_step {S : Finset ℕ} {u : ℕ → ℕ} {s r : ℕ} (hs : s ≤ 3)
    (size : ∀ i < 1000, bins S u i ≤ 2^62) (cut : ℕ) :
    charge S u (weights r) ≤
      (∑ q ∈ S.filter (fun q => q < cut), u q * weights r (q%1000)) +
      screen (S.filter (fun q => ¬q < cut)) u s r := by
  let Z := S.filter (fun q => ¬q < cut)
  have sz : ∀ i < 1000, bins Z u i ≤ 2^62 := by
    intro i hi
    refine le_trans ?_ (size i hi)
    unfold bins
    apply sum_le_sum_of_subset
    intro q hq
    obtain ⟨ha,hb⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,hb⟩
  have h := screen_ok (u:=u) (r:=r) hs sz
  rw [charge_eq sz (bounded r)] at h
  rw [charge_eq size (bounded r),
    ← sum_filter_add_sum_filter_not S (fun q => q < cut) (fun q => u q * weights r (q%1000))]
  exact Nat.add_le_add_left h _

#print axioms screen_ok
#print axioms screen_step
end RecordPacking.Inner
