import RibbonTau
import UniformTail
namespace RecordPacking.Paired
open Finset OMA.S_oeis_a397260
set_option maxHeartbeats 3600000 in
theorem middle {m t R b : ℕ} (hm : 0 < m) (hk : m < 10*10^(t+20))
    (row : JointRow m 10 R (Ico 10 100))
    (price : (R ≤ 5300000000 ∧ 345 ≤ b) ∨ (R ≤ 6370000000 ∧ 405 ≤ b))
    (card : m.divisors.card < 2100000) (s : Finset ℕ) (hd : ∀ d ∈ s, d ∣ m) (hq : ∀ d ∈ s, d*10^7 ≤ m) :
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
  let S1 := s.filter (fun d => d < 10^(t+13))
  have p0 := joint_layer (l:=t+12) (j:=4) hm (by decide : 0<10)
    (by rwa [show t+12+4+4=t+20 by omega]) (by omega) row
    (s:=s.filter (fun d => ¬d < 10^(t+13)))
    (fun d h => hd d (mem_filter.mp h).1)
    (fun d h => leading (le_of_not_gt (mem_filter.mp h).2) (cut d (mem_filter.mp h).1))
  let S2 := S1.filter (fun d => d < 10^(t+12))
  have p1 := joint_layer (l:=t+11) (j:=5) hm (by decide : 0<10)
    (by rwa [show t+11+5+4=t+20 by omega]) (by omega) row
    (s:=S1.filter (fun d => ¬d < 10^(t+12)))
    (fun d h => hd d (mem_filter.mp (mem_filter.mp h).1).1)
    (fun d h => leading (le_of_not_gt (mem_filter.mp h).2) (mem_filter.mp (mem_filter.mp h).1).2)
  have r : (∑ d ∈ S2, digProd d) ≤ 2100000*9^(t+12) := by
    have lim (d : ℕ) (h : d ∈ S2) : digProd d ≤ 9^(t+12) := by
      have small : d < 10^(t+12) := (mem_filter.mp h).2
      have v := digProd_suffix_bound d (t+12)
      rwa [Nat.div_eq_of_lt small,show digProd 0=1 by decide,one_mul] at v
    have sub : S2 ⊆ m.divisors := fun d h => Nat.mem_divisors.mpr ⟨hd d (mem_filter.mp (mem_filter.mp h).1).1,hm.ne'⟩
    calc
      _ ≤ ∑ _d ∈ S2, 9^(t+12) := sum_le_sum lim
      _ = S2.card * 9^(t+12) := by rw [sum_const,smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card sub).trans card.le)
  rw [← sum_filter_add_sum_filter_not s (fun d => d < 10^(t+13)) digProd]
  rw [← sum_filter_add_sum_filter_not S1 (fun d => d < 10^(t+12)) digProd]
  have ht : 0 ≤ 9^t := Nat.zero_le _
  rw [pow_add 9 t 20]
  rw [show t+12+1=t+13 by omega,pow_add 9 t 13] at p0
  rw [show t+11+1=t+12 by omega,pow_add 9 t 12] at p1
  rw [pow_add 9 t 12] at r
  unfold S2 at r
  rcases price with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
    have u := Nat.mul_le_mul_right (9^t) h1 <;>
    have v := Nat.mul_le_mul_right (9^t) h2 <;>
    linarith only [ht,p0,p1,r,u,v]

set_option maxHeartbeats 3600000 in
theorem high {m t R b : ℕ} (hm : 0 < m) (hk : m < 10*10^(t+26))
    (row : JointRow m 10 R (Ico 10 100))
    (price : (R ≤ 5300000000 ∧ 345 ≤ b) ∨ (R ≤ 6370000000 ∧ 405 ≤ b))
    (s : Finset ℕ) (hd : ∀ d ∈ s, d ∣ m) (hq : ∀ d ∈ s, d*10^7 ≤ m) :
    1000 * (∑ d ∈ s, digProd d) ≤ b*9^(t+26) := by
  have cut (d : ℕ) (h : d ∈ s) : d < 10^(t+20) := by
    apply Nat.lt_of_mul_lt_mul_right (a := 10^7)
    rw [← pow_add,show t+20+7=t+26+1 by omega,pow_succ' 10 (t+26)]
    exact (hq d h).trans_lt hk
  have leading {d v : ℕ} (lo : 10^(v+1) ≤ d) (hi : d < 10^(v+2)) :
      d / 10^v ∈ Ico 10 100 := by
    rw [mem_Ico,Nat.le_div_iff_mul_le (by positivity),Nat.div_lt_iff_lt_mul (by positivity),
      ← pow_succ',show 100*10^v=10^(v+2) by ring]
    exact ⟨lo,hi⟩
  let S1 := s.filter (fun d => d < 10^(t+19))
  have p0 := joint_layer (l:=t+18) (j:=4) hm (by decide : 0<10)
    (by rwa [show t+18+4+4=t+26 by omega]) (by omega) row
    (s:=s.filter (fun d => ¬d < 10^(t+19)))
    (fun d h => hd d (mem_filter.mp h).1)
    (fun d h => leading (le_of_not_gt (mem_filter.mp h).2) (cut d (mem_filter.mp h).1))
  let S2 := S1.filter (fun d => d < 10^(t+18))
  have p1 := joint_layer (l:=t+17) (j:=5) hm (by decide : 0<10)
    (by rwa [show t+17+5+4=t+26 by omega]) (by omega) row
    (s:=S1.filter (fun d => ¬d < 10^(t+18)))
    (fun d h => hd d (mem_filter.mp (mem_filter.mp h).1).1)
    (fun d h => leading (le_of_not_gt (mem_filter.mp h).2) (mem_filter.mp (mem_filter.mp h).1).2)
  let S3 := S2.filter (fun d => d < 10^(t+17))
  have p2 := joint_layer (l:=t+16) (j:=6) hm (by decide : 0<10)
    (by rwa [show t+16+6+4=t+26 by omega]) (by omega) row
    (s:=S2.filter (fun d => ¬d < 10^(t+17)))
    (fun d h => hd d (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1)
    (fun d h => leading (le_of_not_gt (mem_filter.mp h).2) (mem_filter.mp (mem_filter.mp h).1).2)
  let S4 := S3.filter (fun d => d < 10^(t+16))
  have p3 := joint_layer (l:=t+15) (j:=7) hm (by decide : 0<10)
    (by rwa [show t+15+7+4=t+26 by omega]) (by omega) row
    (s:=S3.filter (fun d => ¬d < 10^(t+16)))
    (fun d h => hd d (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1).1)
    (fun d h => leading (le_of_not_gt (mem_filter.mp h).2) (mem_filter.mp (mem_filter.mp h).1).2)
  let S5 := S4.filter (fun d => d < 10^(t+15))
  have p4 := joint_layer (l:=t+14) (j:=8) hm (by decide : 0<10)
    (by rwa [show t+14+8+4=t+26 by omega]) (by omega) row
    (s:=S4.filter (fun d => ¬d < 10^(t+15)))
    (fun d h => hd d (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1).1).1)
    (fun d h => leading (le_of_not_gt (mem_filter.mp h).2) (mem_filter.mp (mem_filter.mp h).1).2)
  have r := four_below hm (by decide : 0<10)
    (Short.fifteen_rows 10 (by decide)).1 (t+14) 9
    (by rwa [show t+14+9+3=t+26 by omega]) S5
    (fun d h => hd d (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1).1).1) (fun _ h => (mem_filter.mp h).2)
  have h0 := Nat.mul_le_mul_right (9^t) full_price
  generalize Short.full 10 = C at h0 r
  rw [← sum_filter_add_sum_filter_not s (fun d => d < 10^(t+19)) digProd]
  rw [← sum_filter_add_sum_filter_not S1 (fun d => d < 10^(t+18)) digProd]
  rw [← sum_filter_add_sum_filter_not S2 (fun d => d < 10^(t+17)) digProd]
  rw [← sum_filter_add_sum_filter_not S3 (fun d => d < 10^(t+16)) digProd]
  rw [← sum_filter_add_sum_filter_not S4 (fun d => d < 10^(t+15)) digProd]
  have ht : 0 ≤ 9^t := Nat.zero_le _
  rw [pow_add 9 t 26]
  rw [show t+18+1=t+19 by omega,pow_add 9 t 19] at p0
  rw [show t+17+1=t+18 by omega,pow_add 9 t 18] at p1
  rw [show t+16+1=t+17 by omega,pow_add 9 t 17] at p2
  rw [show t+15+1=t+16 by omega,pow_add 9 t 16] at p3
  rw [show t+14+1=t+15 by omega,pow_add 9 t 15] at p4
  rw [pow_add 9 t 14] at r
  unfold S5 at r
  rcases price with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
    have u := Nat.mul_le_mul_right (9^t) h1 <;>
    have v := Nat.mul_le_mul_right (9^t) h2 <;>
    linarith only [ht,p0,p1,p2,p3,p4,r,h0,u,v]

#print axioms middle
#print axioms high
end RecordPacking.Paired
