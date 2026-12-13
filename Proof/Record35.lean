import Thin4
import Thin5
import Thin11
import Thin13
import Primes6x2
import Primes7x0
import Primes12x0

namespace RecordPacking.Finite
open Finset OMA.S_oeis_a397260 Short Short.Fixed.Frontier Short.Fixed.Frontier.Link
open Thin Pratt
set_option maxHeartbeats 2600000

def Seg (k c : ℕ) : Prop := ∀ m : ℕ, (c-1)*10^k ≤ m → m<c*10^k → m<16*10^k-4 →
    A m < needed k m*9^(k-2)

theorem price_le {m c k : ℕ} (lo : (c-1)*10^k ≤ m) :
    standard c ≤ needed k m := by
  have y {n : ℕ} (g : n<c) : n*10^k ≤ m :=
    (Nat.mul_le_mul_right _ (by omega : n≤c-1)).trans lo
  have s := y (n:=6)
  have t := y (n:=8)
  have u := y (n:=10)
  unfold standard needed
  split_ifs <;> omega

theorem interval {c k : ℕ} (hc : 3≤c) (hk : 8≤k) (h : Matrix.Band c (standard c) 8) :
    Seg k c := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  intro m lo hi _
  have hm : 0<m := lt_of_lt_of_le (Nat.mul_pos (by omega) (by positivity)) lo
  rw [show 8+l-2=8-2+l by omega]
  exact (h m l hm lo hi).trans_le (Nat.mul_le_mul_right _ (price_le lo))

theorem checked_eight {xs : Lookup} {c : ℕ} (hc : 3≤c)
    (screen : Region xs c (c-1) 0) (check : Complete 8 xs) : Seg 8 c := by
  intro m lo hi last
  by_cases h : (bits (m/1000) xs).testBit (m%1000) = true
  · exact Pratt.solve check rfl h last
  have low : 200000000≤m := by omega
  have ok := root_bound (l:=0) screen low lo hi (by simpa using h)
  exact ok.trans_le (Nat.mul_le_mul_right _ (price_le lo))

theorem seg6 : Seg 8 6 := checked_eight (by decide) stripe6_5 all6
theorem seg7 : Seg 8 7 := checked_eight (by decide) stripe7_6 all7
theorem seg12 : Seg 8 12 := checked_eight (by decide) stripe12_11 all12

theorem until8 {m : ℕ} (hm : 0<m) (hi : m<700000000) : A m < needed 8 m * 9^6 := by
  by_cases a : m<359000000
  · have q := beginning (k:=8) (by decide) hm a
    exact q.trans_le (Nat.mul_le_mul_right _ (by unfold needed; split_ifs <;> decide))
  by_cases b : m<400000000
  · exact interval (c:=4) (by decide) (by decide) thin4 m (by omega) b (by omega)
  by_cases d : m<500000000
  · exact interval (c:=5) (by decide) (by decide) thin5 m (by omega) d (by omega)
  by_cases e : m<600000000
  · exact seg6 m (by omega) e (by omega)
  exact seg7 m (by omega) hi (by omega)

theorem record35 : IsRecord 599999988 := by
  refine ⟨by decide,?_⟩
  intro m hm hi
  have h := until8 hm (by omega)
  rw [needed,if_pos (show m<6*10^8-12 from hi)] at h
  exact h.trans_le (lower_six 6)

#print axioms record35
end RecordPacking.Finite