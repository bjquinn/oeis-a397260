import ClipGrid

namespace RecordPacking.Quarter.Last
open Grid (vec)
open Finset Strips Clip

def amount (p r : ℕ) := ∑ q ∈ Ico 1 2049, price p r q

theorem recover {p r : ℕ} (hr : r < 100) (small : 81*DoubleGrid.bound p < guardBit) :
    coeff (lump p) r = amount p r := by
  let h := DoubleGrid.high p
  let v := fun q i => coeff (vec (q%100)) i
  have hv (q i : ℕ) (hi : i < 100) : v q i ≤ 81 :=
    (Grid.table (q%100) (mem_range.mpr (by omega))).2.1 i (mem_range.mpr hi)
  have row (q : ℕ) (hq : q ∈ Ico 1 2049) :
      clip (h q * vec (q%100)) 1611 = block (fun i => price p i q) := by
    have eq : h q * vec (q%100) = block (fun i => h q * v q i) := by
      have u := Grid.unfold_num (vec (q%100)) 100
      rw [Nat.div_eq_of_lt (Grid.table (q%100) (mem_range.mpr (by omega))).1,zero_mul,add_zero] at u
      unfold Clip.block v
      simp only [mul_assoc,← mul_sum,u]
    rw [eq]
    apply clip_eq _ (by decide)
    intro i hi
    have le : h q ≤ DoubleGrid.bound p := by
      rw [DoubleGrid.bound,total_eq]
      exact single_le_sum (fun _ _ => Nat.zero_le _) hq
    rw [mul_comm]
    exact (Nat.mul_le_mul (hv q i hi) le).trans_lt small
  have ok : Checked (amount p) := by
    intro i hi
    apply lt_of_le_of_lt _ (small.trans (by decide : guardBit < base))
    rw [amount,DoubleGrid.bound,total_eq,mul_sum]
    apply sum_le_sum
    intro q _
    rw [mul_comm 81]
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (hv q i hi))
  have e : lump p = block (amount p) := by
    rw [lump,total_eq]
    refine (sum_congr rfl row).trans ?_
    unfold Clip.block amount
    simp only [sum_mul]
    rw [sum_comm]
  rw [e]
  exact at_pos _ _ _ ok hr

#print axioms recover
end RecordPacking.Quarter.Last
