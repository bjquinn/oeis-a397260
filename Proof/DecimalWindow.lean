import DecimalCell
namespace RecordPacking.Inner
open Finset OMA.S_oeis_a397260
open RecordPacking.Short

def Wide (p L : ℕ) (b : ℕ → ℕ) (q : ℕ) : Prop :=
  b q + 3 ≤ L ∧ q ≤ p*10^(b q)

instance (p L : ℕ) (b : ℕ → ℕ) (q : ℕ) : Decidable (Wide p L b q) := by
  unfold Wide
  infer_instance

def upper (p L : ℕ) (b : ℕ → ℕ) (q : ℕ) := lead p (b q) q * 9^(L-b q-3)

def cell (Q lo hi p L r : ℕ) (b v : ℕ → ℕ) :=
  charge ((Ico 1 Q).filter (Wide p L b)) (upper p L b) v +
  ∑ q ∈ (Ico 1 Q).filter (fun q => ¬Wide p L b q), exactCap lo hi q r

theorem cell_ok {m Q lo hi p L r : ℕ} {b v : ℕ → ℕ}
    (hl : 0 < lo) (hm : lo ≤ m) (hu : m ≤ hi)
    (hp : p=m/10^L) (hr : r=m%1000) (weights : Fits r v)
    (hv : ∀ i < 1000, v i ≤ 729)
    (size : ∀ i < 1000, bins ((Ico 1 Q).filter (Wide p L b)) (upper p L b) i ≤ 2^62) :
    (∑ q ∈ Ico 1 Q, via m q) ≤ cell Q lo hi p L r b v := by
  rw [cell,charge_eq size hv,← sum_filter_add_sum_filter_not (Ico 1 Q) (Wide p L b) (via m)]
  apply Nat.add_le_add
  · apply sum_le_sum
    intro q hq
    obtain ⟨h,hlen,hy⟩ := mem_filter.mp hq
    exact separated hp hr (mem_Ico.mp h).1 hlen hy weights
  · exact sum_le_sum fun q hq => exact_ok hl hm hu hr (mem_Ico.mp (mem_filter.mp hq).1).1

theorem cell_pass {m lo hi p L r c j t T : ℕ} {b v : ℕ → ℕ} (hc : c ∈ Ico 2 17)
    (hl : 0 < lo) (hm : lo ≤ m) (hu : m ≤ hi)
    (hp : p=m/10^L) (hr : r=m%1000) (weights : Fits r v)
    (hv : ∀ i < 1000, v i ≤ 729)
    (bound : hi < c*10^(t+j+3))
    (size : ∀ i < 1000, bins ((Ico 1 (B c*10^(j+3))).filter (Wide p L b)) (upper p L b) i ≤ 2^62)
    (ok : 4*9^5 * cell (B c*10^(j+3)) lo hi p L r b v +
      (4*Short.top c+5*Short.full c)*5^j*9^t < 4*9^5*T) : A m < T := by
  have pos := hl.trans_le hm
  have c0 := (mem_Ico.mp hc).1
  have c1 := (mem_Ico.mp hc).2
  let Q := B c*10^(j+3)
  have s := cofactor_sum (Q:=Q) pos
  have hs := cell_ok hl hm hu hp hr weights hv size
  have hb : c ≤ 10*B c := by unfold B; split <;> omega
  obtain ⟨all,front,_⟩ := fifteen_rows c hc
  have tr := four_tail pos (by omega : 0<c) (hu.trans_lt bound) hb all front
    (m.divisors.filter (fun d => d*Q ≤ m))
    (fun d h => (Nat.mem_divisors.mp (mem_filter.mp h).1).1)
    (fun d h => (mem_filter.mp h).2)
  unfold Q at s tr
  linarith only [s,hs,tr,ok]

#print axioms cell_ok
#print axioms cell_pass
end RecordPacking.Inner
