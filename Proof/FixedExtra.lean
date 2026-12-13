import FixedSpecial
namespace RecordPacking.Short.Fixed
open Finset OMA.S_oeis_a397260

def Extra (p r e T : ℕ) : Prop :=
  (r%100=78 ∨ r%100=98 ∨ r%100=88) ∧
  1000 * (triple p r e + ∑ q ∈ (Ico 3 (10^7)).erase 14, other p r e q) +
    Paired.price1000 r * 9^16 < 1000 * (T * 9^14)

theorem extra_bound {m p r e l T : ℕ}
    (hm : 0 < m) (hp : p=m/10^(3+l)) (hr : r=m%10^3)
    (he : m+e < 10*10^(15+l)) (hs : 10^12 ≤ p)
    (exactly : e < 12 → m+e+1=10*10^(15+l))
    (rows : Paired.ThreeRows) (test : Extra p r e T) :
    A m < T*9^(13+l) := by
  have h := cofactor_sum (Q:=10^7) hm
  have a := extra_head hp hr he hs exactly
  obtain ⟨ends,cmp⟩ := test
  have eq : r%100=m%100 := by
    rw [hr,Nat.mod_mod_of_dvd m (by decide : 100 ∣ 10^3)]
  rw [eq] at ends
  have b := Paired.uniform_tail (k:=15+l) hm (by omega) (by omega) ends rows
  have cost : Paired.price1000 r=Paired.price1000 m := by unfold Paired.price1000; rw [eq]
  rw [cost] at cmp
  have d := Nat.mul_lt_mul_of_pos_right cmp (by positivity : 0 < 9^l)
  rw [pow_add 9 15] at b
  rw [pow_add 9 13]
  linarith only [a,b,d,h]

#print axioms extra_bound
end RecordPacking.Short.Fixed
