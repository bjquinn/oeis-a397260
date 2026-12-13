import RibbonMenu
import RibbonSound
import PriceLaw

namespace RecordPacking.Ribbon
open Finset OMA.S_oeis_a397260

theorem prod_step (i : ℕ) : chunk 4 i ≤ 9*product (i/10) := by
  have e : chunk 3 (i/10) = product (i/10) := by
    unfold product
    rw [chunk,chunk,chunk,chunk,one_mul,Nat.div_div_eq_div_mul]
    simp only [Nat.div_div_eq_div_mul]
    ring
  rw [chunk,e,mul_comm]
  exact Nat.mul_le_mul_right _ (by omega)

def liftScore (r g i q : ℕ) :=
  9 * score (field r) (g-1) ((i+9)/10) (q%20)

theorem lift_step (r g i q : ℕ) (hg : 0 < g) :
    liftScore r g i (q%100) ≤ liftScore r g (i+1) (q%100) ∧
    liftScore r g (i+1-10*g) ((q+1)%100) + chunk 4 i * field r (q%100%20) ≤
      liftScore r g (i+1) (q%100) := by
  let t := g-1
  have e := score.eq_2 (field r) t (q%20) (i/10)
  have first := (le_max_left _ _).trans_eq e.symm
  have second := (le_max_right _ _).trans_eq e.symm
  unfold liftScore
  rw [Nat.mod_mod_of_dvd q (by decide : 20 ∣ 100),
      Nat.mod_mod_of_dvd (q+1) (by decide : 20 ∣ 100),
      show (i+1+9)/10=i/10+1 by omega,show (i+1-10*g+9)/10=i/10-t by unfold t; omega]
  constructor
  · apply Nat.mul_le_mul_left
    rcases (show (i+9)/10=i/10 ∨ (i+9)/10=i/10+1 by omega) with h|h
    · rw [h]; exact first
    · rw [h]
  · have u := Nat.mul_le_mul_left 9 second
    rw [mul_add,← mul_assoc 9 (product _), show (q%20+1)%20=(q+1)%20 by omega] at u
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (prod_step i)) _).trans u

theorem row (m r : ℕ) (hr : r=98 ∨ r=88) (hm : m%20=r%20) :
    Paired.JointRow m 10 (cap r) (Ico 10 100) := by
  obtain ⟨we,sm,valid,steps,total⟩ := tableChecked r hr
  refine ⟨fun a => 10*(band r a).1,fun a => 9*(band r a).2,fun i => field r (i%20),
    fun a => liftScore r (band r a).1,?_,?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨u,v⟩ := steps a ha
    have := (mem_Ico.mp ha).1
    exact ⟨by omega,Nat.mul_pos (by decide : 0 < 10) u,v⟩
  · intro q y hy h
    have z := congrArg (fun x => x%20) h
    rw [Nat.mod_mod_of_dvd _ (by decide : 20 ∣ 100),Nat.mod_mod_of_dvd _ (by decide : 20 ∣ 100),hm] at z
    change chunk 2 y ≤ field r (q%100%20)
    rw [Nat.mod_mod_of_dvd q (by decide : 20 ∣ 100)]
    exact valid (q%20) (mem_range.mpr (by omega)) y (mem_range.mpr hy) (by rwa [Nat.mod_mul_mod])
  · intro a ha i _ q
    exact lift_step r _ i q (steps a ha).1
  · intro a ha q
    have test₁ : test r (band r a).1 (band r a).2 = true := by
      rcases hr with rfl|rfl
      · exact band98 a
      · exact band88 a
    apply Nat.mul_le_mul_left
    exact test_ok (fun i hi => sm i (mem_range.mpr hi)) we (steps a ha).1 test₁
      (q%100%20) (by omega)
  · refine le_trans (le_of_eq ?_) total
    apply sum_congr rfl
    intro a ha
    rw [← EvalRows.pair_ok ha, EvalRows.digit_ok]

#print axioms row
end RecordPacking.Ribbon
