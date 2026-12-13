import JointLayer
namespace RecordPacking.Paired
open Finset OMA.S_oeis_a397260

theorem full_price : 9*Short.full 10*100 ≤ 3880*(4*45^2*405*9) := by
  have h := (Short.fifteen_rows 10 (by decide)).2.2
  have u : Short.top 10 = Short.full 10 := by
    unfold Short.top Short.full Short.lowerPairs
    apply congrArg (Short.total 10)
    ext a
    rw [mem_filter,mem_Ico,show Short.B 10 = 1 by decide]
    omega
  rw [u,show Short.cap100 10=3880 by decide] at h
  omega

set_option maxHeartbeats 1600000 in
theorem tail {m t R b : ℕ} (hm : 0 < m) (hk : m < 10*10^(t+20))
    (row : JointRow m 10 R (Ico 10 100))
    (price : (R ≤ 3490000000 ∧ 345 ≤ b) ∨ (R ≤ 4910000000 ∧ 405 ≤ b))
    (s : Finset ℕ) (hd : ∀ d ∈ s, d ∣ m) (hq : ∀ d ∈ s, d*10^7 ≤ m) :
    1000 * (∑ d ∈ s, digProd d) ≤ b*9^(t+20) := by
  have cut (d : ℕ) (h : d ∈ s) : d < 10^(t+14) := by
    apply Nat.lt_of_mul_lt_mul_right (a := 10^7)
    rw [← pow_add,show t+14+7=t+20+1 by omega,pow_succ' 10 (t+20)]
    exact (hq d h).trans_lt hk
  have leading {d v : ℕ} (lo : 10^(v+1) ≤ d) (hi : d < 10^(v+2)) :
      d / 10^v ∈ Ico 10 100 := by
    rw [mem_Ico,Nat.le_div_iff_mul_le (by positivity),Nat.div_lt_iff_lt_mul (by positivity),
      ← pow_succ',show 100*10^v=10^(v+2) by ring]
    exact ⟨lo,hi⟩
  let S := s.filter (fun d => d < 10^(t+13))
  have p := joint_layer (l:=t+12) (j:=4) hm (by decide : 0<10)
    (by rwa [show t+12+4+4=t+20 by omega]) (by omega) row
    (s:=s.filter (fun d => ¬d < 10^(t+13)))
    (fun d h => hd d (mem_filter.mp h).1)
    (fun d h => leading (le_of_not_gt (mem_filter.mp h).2) (cut d (mem_filter.mp h).1))
  have q := joint_layer (l:=t+11) (j:=5) hm (by decide : 0<10)
    (by rwa [show t+11+5+4=t+20 by omega]) (by omega) row
    (s:=S.filter (fun d => ¬d < 10^(t+12)))
    (fun d h => hd d (mem_filter.mp (mem_filter.mp h).1).1)
    (fun d h => leading (le_of_not_gt (mem_filter.mp h).2) (mem_filter.mp (mem_filter.mp h).1).2)
  have r := four_below hm (by decide : 0<10)
    (Short.fifteen_rows 10 (by decide)).1 (t+11) 6
    (by rwa [show t+11+6+3=t+20 by omega]) (S.filter (fun d => d < 10^(t+12)))
    (fun d h => hd d (mem_filter.mp (mem_filter.mp h).1).1)
    (fun d h => (mem_filter.mp h).2)
  have h0 := Nat.mul_le_mul_right (9^t) full_price
  rw [← sum_filter_add_sum_filter_not s (fun d => d < 10^(t+13)) digProd,
    ← sum_filter_add_sum_filter_not (s.filter (fun d => d < 10^(t+13))) (fun d => d < 10^(t+12)) digProd]
  have ht : 0 ≤ 9^t := Nat.zero_le _
  generalize Short.full 10 = C at h0 r
  rw [pow_add 9 t 20]
  rw [show t+12+1=t+13 by omega,pow_add 9 t 13] at p
  rw [show t+11+1=t+12 by omega,pow_add 9 t 12] at q
  rw [pow_add 9 t 11] at r
  unfold S at r q
  rcases price with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
    have u := Nat.mul_le_mul_right (9^t) h1 <;>
    have v := Nat.mul_le_mul_right (9^t) h2 <;>
    linarith only [ht,p,q,r,h0,u,v]

#print axioms tail
end RecordPacking.Paired
