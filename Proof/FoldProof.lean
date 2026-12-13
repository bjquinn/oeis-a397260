import FoldDefs
namespace RecordPacking.Matrix
open Simd Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 4500

theorem split_vec (a b : ℕ) (f : ℕ → ℕ) :
    vec (a+b) f = vec a f + base^a * vec b (fun i => f (a+i)) := by
  induction a generalizing f with
  | zero => simp [vec]
  | succ a ih =>
    rw [Nat.succ_add,vec,ih]
    conv => rhs; lhs; rw [vec]
    simp only [Nat.succ_add, Nat.add_succ, pow_succ]
    ring

set_option exponentiation.threshold 8800 in
theorem block_eq (k : ℕ) (h : k<10) {f : ℕ → ℕ} (hf : ∀ i<1000, f i<base) :
    (vec 1000 f >>> (8800*k)) % ((1:ℕ) <<< 8800) = vec 100 (fun i => f (100*k+i)) := by
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,
      show (2:ℕ)^8800=base^100 from pow_mul 2 88 100,
      show (2:ℕ)^(8800*k)=base^(100*k) by rw [base,← pow_mul,← mul_assoc];rfl]
  have z : vec (100*k) f < base^(100*k) := vec_lt f (fun i hi => hf i (by omega))
  have q : 1000=100*k+(100+(900-100*k)) := by omega
  rw [q,split_vec, Nat.add_mul_div_left _ _ (by unfold base; positivity),
      Nat.div_eq_of_lt z,zero_add,split_vec,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
  exact vec_lt _ (fun i hi => hf _ (by omega))

theorem portions_ok {f : ℕ → ℕ} (hf : ∀ i<1000, f i<base) (k : ℕ) (hk : k≤10) :
    portions (vec 1000 f) k = vec 100 (fun i => ∑ j ∈ range k, f (100*j+i)) := by
  induction k with
  | zero =>
    simp only [portions,range_zero,sum_empty]
    simpa using (vec_mul 0 100 (fun _ => 1))
  | succ k ih =>
    rw [portions,ih (by omega),block_eq k (by omega) hf,vec_add]
    simp only [sum_range_succ]

theorem portion_cost (f : ℕ → ℕ) (r k : ℕ) :
    (∑ i ∈ range 100, (∑ j ∈ range k, f (100*j+i))*weights i r) =
    ∑ i ∈ range (100*k), f i*weights (i%100) r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_add,← ih,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [sum_range_succ,add_mul,show (100*k+i)%100=i by omega]

theorem folded_eq {f : ℕ → ℕ} (hf : ∀ i<1000, f i≤200*9^14) :
    folded (vec 1000 f) = rows (vec 1000 f) := by
  have sm (i : ℕ) (hi : i<1000) : f i<base := (hf i hi).trans_lt (by decide)
  have e : (Ico 0 (0+2^7)).filter (fun i : ℕ => i < 100) = range 100 := by
    ext i
    simp only [mem_filter,mem_Ico,mem_range]
    omega
  let v := fun i => ∑ j ∈ range 10, f (100*j+i)
  have small (i : ℕ) (hi : i<100) : v i < base := by
    have h : v i ≤ ∑ _j ∈ range 10, 200*9^14 :=
      sum_le_sum (fun j hj => hf _ (by have := mem_range.mp hj; omega))
    exact h.trans_lt (by rw [sum_const,card_range,smul_eq_mul]; decide)
  rw [folded,Strips.total_eq,← sum_filter,e,rows_eq sm]
  refine Eq.trans ?_ ((vec_sum 100 100 (fun i j => v i * weights i j)).trans ?_)
  · apply sum_congr rfl
    intro i h
    rw [portions_ok sm 10 (by decide),read_vec (mem_range.mp h) small,verified _ h,bank_eq,vec_mul]
  · exact vec_congr (fun r _ => portion_cost f r 10)

#print axioms folded_eq
end RecordPacking.Matrix