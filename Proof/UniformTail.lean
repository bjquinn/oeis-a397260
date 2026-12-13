import PairedTail
import TransitionTail
namespace RecordPacking.Paired
open Finset OMA.S_oeis_a397260

def price1000 (m : ℕ) := if m%100=88 then 405 else 345

def ThreeRows : Prop :=
  JointRow 78 10 3490000000 (Ico 10 100) ∧
  JointRow 98 10 3490000000 (Ico 10 100) ∧
  JointRow 88 10 4910000000 (Ico 10 100)

theorem same {m r R : ℕ} (e : m%100=r) (h : JointRow r 10 R (Ico 10 100)) :
    JointRow m 10 R (Ico 10 100) := by
  obtain ⟨g,M,v,f,ha,w,s,t,h⟩ := h
  refine ⟨g,M,v,f,ha,?_,s,t,h⟩
  intro q y hy he
  apply w q y hy
  rw [← e, Nat.mod_mod]
  exact he

theorem uniform_tail {m k : ℕ} (hm : 0 < m) (hk : 15 ≤ k) (hi : m < 10*10^k)
    (ends : m%100=78 ∨ m%100=98 ∨ m%100=88) (rows : ThreeRows) :
    1000*(∑ d ∈ m.divisors.filter (fun d => d*10^7 ≤ m), digProd d) ≤
      price1000 m * 9^k := by
  by_cases small : k < 20
  · have five : m%1000%5 ≠ 0 := by omega
    have v := Smooth.transition_tail (l:=k-6) (b:=0) hm
      (by rw [show k-6+7=k+1 by omega,pow_succ']; exact hi)
      (by omega) (by decide) five (by omega)
    rw [show Smooth.ceiling 0 = 164139 by decide] at v
    have h : 345 ≤ price1000 m := by unfold price1000; split <;> decide
    apply le_trans _ (Nat.mul_le_mul_right _ h)
    have pow : 9^k=9^(k-6)*9^6 := by rw [← pow_add,Nat.sub_add_cancel (by omega : 6 ≤ k)]
    rw [pow]
    omega
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
  rw [Nat.add_comm 20] at hi ⊢
  have go {R : ℕ} (row : JointRow m 10 R (Ico 10 100))
      (bounds : (R ≤ 3490000000 ∧ 345 ≤ price1000 m) ∨
                (R ≤ 4910000000 ∧ 405 ≤ price1000 m)) :=
    tail hm hi row bounds (m.divisors.filter (fun d => d*10^7 ≤ m))
      (fun d h => (Nat.mem_divisors.mp (mem_filter.mp h).1).1)
      (fun d h => (mem_filter.mp h).2)
  obtain ⟨a,b,c⟩ := rows
  rcases ends with h|h|h
  · exact go (same h a) (by unfold price1000; rw [h]; decide)
  · exact go (same h b) (by unfold price1000; rw [h]; decide)
  · exact go (same h c) (by unfold price1000; rw [h]; decide)

#print axioms uniform_tail
end RecordPacking.Paired
