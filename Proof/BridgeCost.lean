import Bridge
namespace RecordPacking.Short.Fixed.Frontier.Link
open Finset OMA.S_oeis_a397260

theorem relax {p r c u v S : ℕ} (hu : u ≤ 12) (hs : u ≠ 1)
    (le : u ≤ v) (h : tested p r c u S) : tested p r c v S := by
  have zero (q : ℕ) : loss p u v q = 0 := by
    rw [loss,if_neg (by omega),if_neg (by omega)]
  have z : bill p u v = 0 := by simp [bill,zero]
  have b (q : ℕ) := fee p r c u v q
  simp only [zero,add_zero] at b
  apply transfer hu _ _ h
  · have h1 := b 1
    have h2 := b 2
    rw [z,add_zero]
    unfold paired
    dsimp only
    split_ifs <;> omega
  · simp [z]

def cost (p u v : ℕ) := loss p u v 1 + loss p u v 2 + bill p u v

theorem across {p r c u v S T : ℕ} (hu : u ≤ 12)
    (ordinary : ¬(c=10 ∧ r%10=8))
    (bound : cost p u v + S*9^14 ≤ T*9^14)
    (h : tested p r c u S) : tested p r c v T := by
  unfold cost at bound
  apply transfer hu _ _ h
  · have h1 := fee p r c u v 1
    have h2 := fee p r c u v 2
    unfold paired
    dsimp only
    split_ifs <;> omega
  · intros; omega

def lastP : ℕ := 10*10^12-1

theorem lower_pair : 972*9^14 ≤ paired lastP 998 10 1 := by
  have one (q y : ℕ) (hy : y < 10^3) (eq : q*y%10^3 = 998) (hi : 1 < q*(10^3-y)) :
      9 * digProd (lastP/q) * chunk 3 y ≤ allowance lastP 998 10 1 q := by
    have b := le_sup (f := fun z =>
      if q*z % (10^3) = 998 then
        (if q*(lastP/q+1)=10*10^12 ∧ q*(10^3-z) ≤ 1 then 8 else 9) *
          digProd (lastP/q) * chunk 3 z else 0) (mem_range.mpr hy)
    change (if q*y % (10^3) = 998 then
      (if q*(lastP/q+1)=10*10^12 ∧ q*(10^3-y) ≤ 1 then 8 else 9) *
        digProd (lastP/q) * chunk 3 y else 0) ≤ allowance lastP 998 10 1 q at b
    rwa [if_pos eq,if_neg (by omega)] at b
  unfold paired
  dsimp only
  rw [if_neg (by omega)]
  exact le_trans (by decide +kernel) (Nat.add_le_add
    (one 1 998 (by decide) (by decide) (by decide))
    (one 2 999 (by decide) (by decide) (by decide)))

theorem back {v : ℕ} (hv : 4 ≤ v) (h : tested lastP 998 10 1 1017) :
    tested lastP 998 10 v 846 := by
  have b : bill lastP 1 v = bill lastP 1 4 := by
    unfold bill
    apply sum_congr rfl
    intro q _
    simp only [loss,if_neg (show ¬ (v<1 ∧ q≤1) by omega),if_neg (show ¬ ((4:ℕ)<1 ∧ q≤1) by omega)]
  have small : bill lastP 1 4 ≤ 9*9^14 := by decide +kernel
  apply transfer (by decide) _ _ h
  · have cap : paired lastP 998 10 v ≤ 88*9^15 := by
      unfold paired
      dsimp only
      rw [if_pos (show 10=10 ∧ 9*10^12 ≤ lastP ∧ 998%10=8 ∧ 2 ≤ v from
        ⟨rfl,by decide,by decide,by omega⟩)]
      exact min_le_right _ _
    have := lower_pair
    omega
  · intro he
    exact False.elim ((by decide : lastP/10^6 ≠ 9799999) he)

def Simple (c e T : ℕ) : Prop :=
  ¬(c=10 ∧ (999-e)%10=8) ∧ excluded c ≤ 12 ∧
  cost (c*10^12-1) (excluded c) e + standard c*9^14 ≤ T*9^14

instance (c e T : ℕ) : Decidable (Simple c e T) := by unfold Simple; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem menu : ∀ x ∈ boundary,
    let c := x.1
    let e := x.2.1
    let T := x.2.2
    (c=10 ∧ e=1 ∧ T=1017) ∨ Simple c e T := by decide +kernel

#print axioms relax
#print axioms across
#print axioms back
#print axioms menu
end RecordPacking.Short.Fixed.Frontier.Link
