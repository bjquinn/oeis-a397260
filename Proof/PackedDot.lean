import RibbonVec

namespace RecordPacking.Inner
open Finset

def packed (B n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * B^i
def rev (B n : ℕ) (g : ℕ → ℕ) := ∑ j ∈ range n, g j * B^(n-j)
def read (B n x y : ℕ) := (x*y/B^n)%B

/-- One ordinary multiplication gives a dot product. The conservative
    n-squared bound handles all lower coefficients at once. -/
theorem read_eq {B n A C : ℕ} (f g : ℕ → ℕ) (hn : 0 < n)
    (hf : ∀ i < n, f i ≤ A) (hg : ∀ i < n, g i ≤ C)
    (hB : n*n*(A*C) < B) :
    read B n (packed B n f) (rev B n g) = ∑ i ∈ range n, f i*g i := by
  let low (i j : ℕ) := if i < j then f i*g j*B^(i+(n-j)) else 0
  let high (i j : ℕ) := if j < i then f i*g j*B^(i-j-1) else 0
  let mid (i j : ℕ) := if i = j then f i*g j else 0
  have hb : 0 < B := by omega
  have split (i j : ℕ) (hj : j < n) :
      f i * B^i * (g j * B^(n-j)) = low i j +
        (mid i j + high i j * B) * B^n := by
    unfold low mid high
    rcases lt_trichotomy i j with h|h|h
    · rw [if_pos h,if_neg h.ne,if_neg (not_lt_of_ge h.le),pow_add]
      ring
    · subst j
      rw [if_neg (lt_irrefl i),if_pos rfl,if_neg (lt_irrefl i)]
      rw [show B^n=B^i*B^(n-i) by rw [← pow_add,Nat.add_sub_of_le hj.le]]
      ring
    · rw [if_neg (not_lt_of_ge h.le),if_neg (ne_of_gt h),if_pos h]
      calc
        _ = f i*g j*B^(i+(n-j)) := by rw [pow_add]; ring
        _ = _ := by
          rw [show i+(n-j)=i-j-1+1+n by omega,pow_add,pow_succ]
          ring
  let L := ∑ i ∈ range n, ∑ j ∈ range n, low i j
  let U := ∑ i ∈ range n, ∑ j ∈ range n, high i j
  let M := ∑ i ∈ range n, f i*g i
  have identity : packed B n f * rev B n g = L+(M+U*B)*B^n := by
    unfold packed rev L M U
    rw [sum_mul]
    simp only [sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have same : ∑ j ∈ range n, mid i j = f i*g i := by simp [mid,hi]
    rw [mul_sum,← same,← sum_add_distrib,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    exact split i j (mem_range.mp hj)
  have lt : L < B^n := by
    calc
      L ≤ ∑ _i ∈ range n, ∑ _j ∈ range n, (A*C)*B^(n-1) := by
        apply sum_le_sum
        intro i hi
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        unfold low
        split
        next h =>
          exact Nat.mul_le_mul (Nat.mul_le_mul (hf i (mem_range.mp hi)) (hg j hj'))
            (Nat.pow_le_pow_right hb (by omega))
        next => exact Nat.zero_le _
      _ = n*n*(A*C)*B^(n-1) := by simp [sum_const]; ring
      _ < B*B^(n-1) := Nat.mul_lt_mul_of_pos_right hB (pow_pos hb _)
      _ = B^n := by rw [← pow_succ',Nat.sub_add_cancel hn]
  have mt : M < B := by
    calc
      M ≤ ∑ _i ∈ range n, A*C := sum_le_sum fun i hi =>
        Nat.mul_le_mul (hf i (mem_range.mp hi)) (hg i (mem_range.mp hi))
      _ = n*(A*C) := by simp
      _ ≤ n*n*(A*C) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hn)
      _ < _ := hB
  unfold read
  rw [identity,Nat.add_mul_div_right _ _ (pow_pos hb _),Nat.div_eq_of_lt lt,
      zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt mt]

#print axioms read_eq
end RecordPacking.Inner
