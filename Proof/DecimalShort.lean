import DecimalWindow
namespace RecordPacking.Inner
open Finset OMA.S_oeis_a397260

def massAll : ℕ → ℕ
  | 0 => 0
  | n+1 => 45*(massAll n+1)

theorem mass_all (n : ℕ) :
    (∑ d ∈ Ico 1 (10^n), digProd d) = massAll n := by
  induction n with
  | zero => simp [massAll]
  | succ n ih =>
    have h : 1 ≤ (10:ℕ)^n := pow_pos (by decide : 0 < (10:ℕ)) n
    have row : ∑ p ∈ Ico 1 (10^n), ∑ i ∈ range 10, digProd (p*10+i) =
        (∑ p ∈ Ico 1 (10^n), digProd p) * 45 := by
      rw [sum_mul]
      apply sum_congr rfl
      intro p hp
      rw [mul_comm (digProd p) 45, ← show (∑ i ∈ range 10, i) = 45 by decide, sum_mul]
      exact sum_congr rfl (fun i hi => digProd_append (mem_Ico.mp hp).1 (mem_range.mp hi))
    have short : (∑ d ∈ range 1, digProd d) = 1 := by decide +kernel
    have single : (∑ p ∈ range 1, ∑ i ∈ range 10, digProd (p*10+i)) = 46 := by decide +kernel
    have e := sum_range_add_sum_Ico digProd (show 1 ≤ (10:ℕ)^(n+1) from pow_pos (by decide : 0 < (10:ℕ)) (n+1))
    rw [short,pow_succ 10 n,sum_tens,
        ← sum_range_add_sum_Ico (fun p => ∑ i ∈ range 10, digProd (p*10+i)) h,
        row,ih,single] at e
    rw [massAll,pow_succ 10 n]
    omega

theorem short_pass {m Q lo hi p L r t T : ℕ} {b v : ℕ → ℕ}
    (hl : 0 < lo) (hm : lo ≤ m) (hu : m ≤ hi)
    (hp : p=m/10^L) (hr : r=m%1000) (weights : Fits r v)
    (hv : ∀ i < 1000, v i ≤ 729)
    (bound : hi < 10^t*Q)
    (size : ∀ i < 1000, bins ((Ico 1 Q).filter (Wide p L b)) (upper p L b) i ≤ 2^62)
    (ok : cell Q lo hi p L r b v + massAll t < T) : A m < T := by
  have pos := hl.trans_le hm
  have s := cofactor_sum (Q:=Q) pos
  have hs := cell_ok hl hm hu hp hr weights hv size
  have tr : (∑ d ∈ m.divisors.filter (fun d => d*Q ≤ m), digProd d) ≤ massAll t := by
    rw [← mass_all]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
    intro d hd
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    exact mem_Ico.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 pos,
      Nat.lt_of_mul_lt_mul_right (h.trans_lt (hu.trans_lt bound))⟩
  linarith only [s,hs,tr,ok]
#print axioms mass_all
#print axioms short_pass
end RecordPacking.Inner
