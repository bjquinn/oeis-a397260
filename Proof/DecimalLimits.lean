import DecimalShort
namespace RecordPacking.Inner
open Finset OMA.S_oeis_a397260
open RecordPacking.Short

def weights (r a : ℕ) :=
  (range 1000).sup fun y => if a*y%1000=r then chunk 3 y else 0

theorem fits (r : ℕ) : Fits r (weights r) := by
  intro a _ y hy h
  unfold weights
  apply le_trans _ (le_sup (mem_range.mpr hy))
  rw [if_pos h]

theorem bounded (r : ℕ) : ∀ i < 1000, weights r i ≤ 729 := by
  intro i _
  unfold weights
  apply Finset.sup_le
  intro y _
  split
  next =>
    rw [chunk,chunk,chunk,chunk,one_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega : y/10/10%10 ≤ 9)
      (by omega : y/10%10 ≤ 9)) (by omega : y%10 ≤ 9)
  next => decide

theorem upper_le {p L q : ℕ} {b : ℕ → ℕ} (lim : (p+1)*10^L ≤ 10^16)
    (size : Wide p L b q) :
    upper p L b q ≤ 9^13 := by
  have a := size.1
  have hl : L ≤ 16 := by
    have x : 10^L ≤ (10:ℕ)^16 := (Nat.le_mul_of_pos_left _ (Nat.succ_pos p)).trans lim
    by_contra! lt
    exact (not_lt_of_ge x) ((show (10:ℕ)^16 < 10^17 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) lt))
  have small : (p+1)*10^(b q) ≤ 10^(16-(L-b q)) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 10^(L-b q))
    rw [mul_assoc,← pow_add,← pow_add,show b q+(L-b q)=L by omega,
      show 16-(L-b q)+(L-b q)=16 by omega]
    exact lim
  have top : lead p (b q) q ≤ 9^(16-(L-b q)) := by
    unfold lead
    apply Finset.sup_le
    intro d hd
    have e : d < 10^(16-(L-b q)) := by
      have x := ((mem_Icc.mp hd).2).trans (Nat.div_le_self _ _)
      have t : 0 < (p+1)*10^(b q) := by positivity
      omega
    have v := digProd_suffix_bound d (16-(L-b q))
    rwa [Nat.div_eq_of_lt e,show digProd 0=1 by decide,one_mul] at v
  refine (Nat.mul_le_mul_right _ top).trans_eq ?_
  rw [← pow_add,show 16-(L-b q)+(L-b q-3)=13 by omega]

theorem bins_le {p L Q : ℕ} (b : ℕ → ℕ) (lim : (p+1)*10^L ≤ 10^16) (hq : Q ≤ 200000) :
    ∀ i < 1000, bins ((Ico 1 Q).filter (Wide p L b)) (upper p L b) i ≤ 2^62 := by
  intro i _
  let S := ((Ico 1 Q).filter (Wide p L b)).filter (fun q => q%1000=i)
  have sub : S ⊆ range Q := by
    intro q h
    exact mem_range.mpr (mem_Ico.mp (mem_filter.mp (mem_filter.mp h).1).1).2
  have card : S.card ≤ 200000 := (card_le_card sub).trans (by rwa [card_range])
  calc
    _ ≤ ∑ _q ∈ S, (9:ℕ)^13 :=
      sum_le_sum (fun _ h => upper_le lim (mem_filter.mp (mem_filter.mp h).1).2)
    _ = S.card * 9^13 := by simp
    _ ≤ 200000*9^13 := Nat.mul_le_mul_right _ card
    _ ≤ _ := by decide

theorem finite_pass {m lo hi p L r c j t T : ℕ} (b : ℕ → ℕ) (hc : c ∈ Ico 2 17)
    (hl : 0 < lo) (hm : lo ≤ m) (hu : m ≤ hi)
    (hp : p=m/10^L) (hr : r=m%1000)
    (lim : (p+1)*10^L ≤ 10^16) (bound : hi < c*10^(t+j+3))
    (hq : B c*10^(j+3) ≤ 200000)
    (ok : let z := cell (B c*10^(j+3)) lo hi p L r b (weights r)
          4*9^5*z + (4*Short.top c+5*Short.full c)*5^j*9^t < 4*9^5*T ∨
          z + massAll (t+1) < T) : A m < T := by
  have small : hi < 10^(t+1)*(B c*10^(j+3)) := by
    have hb : c ≤ 10*B c := by
      obtain ⟨_,u⟩ := mem_Ico.mp hc
      unfold B
      split <;> omega
    exact bound.trans_le ((Nat.mul_le_mul_right _ hb).trans_eq (by ring))
  rcases ok with a|a
  · exact cell_pass hc hl hm hu hp hr (fits r) (bounded r) bound (bins_le b lim hq) a
  · exact short_pass hl hm hu hp hr (fits r) (bounded r) small (bins_le b lim hq) a

#print axioms finite_pass
end RecordPacking.Inner
