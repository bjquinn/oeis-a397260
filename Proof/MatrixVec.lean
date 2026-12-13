import MatrixTable
namespace RecordPacking.Matrix
open Finset Simd
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000

theorem bank_eq (i n : ℕ) : bank i n = vec n (weights i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bank,ih,vec_end,Nat.shiftLeft_eq,pow_mul,mul_comm (weights i n)]
    rfl

theorem read_vec {i n : ℕ} {f : ℕ → ℕ} (hi : i<n) (hf : ∀ k<n, f k<base) :
    read (vec n f) i = f i := by
  unfold read
  rw [Nat.shiftRight_eq_div_pow,pow_mul]
  change vec n f/base^i%base=f i
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [pow_zero,Nat.div_one,vec_mod _ _ (hf 0 (by omega))]
    | succ i =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,vec_div _ _ (hf 0 (by omega))]
      exact ih (f:=fun k => f (k+1)) (by omega) (fun k hk => hf _ (by omega))

theorem cap_eq (t : ℕ) : cap t = vec 100 (fun _ => t) := by
  have z : ((1:ℕ) <<< 8800)-1 = vec 100 (fun _ => 1)*(base-1) := by decide +kernel
  rw [cap,z,← mul_assoc,Nat.mul_div_cancel _ (by decide : 0 < base-1),vec_mul]
  simp

theorem vec_sum (k n : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ i ∈ range k, vec n (f i)) = vec n (fun j => ∑ i ∈ range k, f i j) := by
  induction k with
  | zero =>
    simp only [range_zero,sum_empty]
    simpa using (vec_mul 0 n (fun _ => 1))
  | succ k ih => simp only [sum_range_succ,ih,vec_add]

def cost (g : ℕ → ℕ) (r : ℕ) := ∑ i ∈ range 1000, g i * weights (i%100) r

theorem rows_eq {g : ℕ → ℕ} (hg : ∀ k<1000, g k < base) :
    rows (vec 1000 g) = vec 100 (cost g) := by
  have e : (Ico 0 (0+2^10)).filter (fun i : ℕ => i < 1000) = range 1000 := by
    ext i
    simp only [mem_filter,mem_Ico,mem_range]
    omega
  rw [rows,Strips.total_eq,← sum_filter,e]
  refine Eq.trans ?_ (vec_sum 1000 100 (fun i j => g i * weights (i%100) j))
  apply sum_congr rfl
  intro i h
  rw [read_vec (mem_range.mp h) hg,verified _ (mem_range.mpr (by omega)),bank_eq,vec_mul]

theorem cleared {g : ℕ → ℕ} {t r : ℕ} (hr : r<100)
    (hg : ∀ i<1000, g i ≤ 200*9^14)
    (ok : read (failures (vec 1000 g) t) r = 0) : cost g r < t := by
  have hc (s : ℕ) (hs : s<100) : cost g s < H := by
    have h : cost g s ≤ ∑ _i ∈ range 1000, 200*9^14*81 := by
      apply sum_le_sum
      intro i hi
      exact Nat.mul_le_mul (hg i (mem_range.mp hi))
        ((Grid.table (i%100) (mem_range.mpr (by omega))).2.1 s (mem_range.mpr hs))
    exact h.trans_lt (by rw [sum_const,card_range,smul_eq_mul]; decide)
  have y (i : ℕ) (hi : i<100) : cost g i+(H-t) < base := by
    have := hc i hi
    unfold H base at *
    omega
  rw [failures,rows_eq (fun i hi => (hg i hi).trans_lt (by decide)),cap_eq,cap_eq,vec_add,
    vec_and _ _ y (fun _ _ => by decide),read_vec hr
      (fun _ _ => Nat.and_lt_two_pow _ (by decide : H < base)),bit_value (y r hr)] at ok
  split at ok
  · exact False.elim (by revert ok; decide)
  · omega

#print axioms cleared
end RecordPacking.Matrix