import FullGrid
import ExtendBuy
namespace RecordPacking.Extend
open Finset Strips Short OMA.S_oeis_a397260 Inner Short.Fixed.Frontier
open Grid (vec table)

theorem full_ok {P p : ℕ} (r : ℕ) (lo : 4000000 ≤ P) (hi : P < 5000000)
    (eq : P/10000=p) (h : FullPass p) : Cheap P r 5 582 := by
  obtain ⟨x,z,safe,hx,good,all⟩ := h
  have hr : r%100<100 := by omega
  have ok := all (r%100) (mem_range.mpr hr)
  rw [flag,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with v|v
  · have t := good _ (mem_range.mpr hr) v
    rw [← hx,Grid.big_eq vec p (fun a ha => (table a (mem_range.mpr ha)).1)] at t
    have cap (i : ℕ) (hi : i < 100) : Grid.worth vec p i < base := by
      apply lt_of_le_of_lt _ safe
      rw [Grid.worth,Grid.bound,total_eq,mul_sum]
      apply sum_le_sum
      intro q _
      rw [mul_comm 81]
      exact Nat.mul_le_mul_left _ ((Grid.table (q%100) (mem_range.mpr (by omega))).2.1 i (mem_range.mpr hi))
    rw [at_pos (Grid.worth vec p) _ _ cap hr] at t
    exact Uniform.bought (t:=19251614) (by decide) (by omega) (by omega) eq
      (by decide) t
  have b := List.all_eq_true.mp v (P/1000%10) (List.mem_range.mpr (by omega))
  exact done_visit (k:=2) (p:=p*10+P/1000%10) lo hi (by decide) (by omega) b


#print axioms full_ok
end RecordPacking.Extend
