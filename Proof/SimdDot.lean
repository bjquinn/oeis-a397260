import SimdVec
import PackedDot
namespace RecordPacking.Simd
open Finset

def backwards (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => base * backwards g n + g n

theorem reverse_eq (g : ℕ → ℕ) (n : ℕ) :
    Inner.rev base n g = base * backwards g n := by
  induction n with
  | zero => simp [Inner.rev,backwards]
  | succ n ih =>
    unfold Inner.rev at *
    rw [sum_range_succ,backwards,mul_add,← ih,mul_sum]
    congr 1
    · apply sum_congr rfl
      intro j hj
      have l := mem_range.mp hj
      rw [show n+1-j=n-j+1 by omega,pow_succ]
      ring
    · rw [show n+1-n=1 by omega,pow_one,mul_comm]

theorem forward_eq (f : ℕ → ℕ) (n : ℕ) :
    Inner.packed base n f = vec n f := by
  induction n with
  | zero => simp [Inner.packed,vec]
  | succ n ih =>
    unfold Inner.packed at *
    rw [sum_range_succ,ih,vec_end,mul_comm (f n)]

set_option exponentiation.threshold 88000 in
theorem dot_eq (f g : ℕ → ℕ) (hf : ∀ i < 1000, f i ≤ 8192*9^14)
    (hg : ∀ i < 1000, g i ≤ 1024) :
    dot (vec 1000 f) (backwards g 1000) = ∑ i ∈ range 1000, f i * g i := by
  have a := Inner.read_eq f g (by decide) hf hg (by decide : 1000*1000*(8192*9^14*1024) < base)
  rw [Inner.read,forward_eq,reverse_eq,show base^1000=base*base^999 from pow_succ' base 999,
    mul_left_comm (vec 1000 f),Nat.mul_div_mul_left _ _ (by decide : 0<base)] at a
  rw [dot,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,show (2:ℕ)^87912=base^999 from pow_mul 2 88 999]
  exact a

#print axioms dot_eq
end RecordPacking.Simd
