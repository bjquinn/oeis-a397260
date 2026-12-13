import BlockLaw
import PairFinal
namespace RecordPacking.Window
open Finset Short Strips OMA.S_oeis_a397260 Short.Fixed.Frontier
open Short.Fixed.Frontier.Link

theorem chain {a b c u v w : ℕ} (f : ℕ → ℕ) (ha : 1≤a) (hab : a≤b) (hbc : b≤c)
    (x : (∑ q ∈ Ico 1 a, f q) ≤ u)
    (y : (∑ q ∈ Ico a b, f q) ≤ v)
    (z : (∑ q ∈ Ico b c, f q) ≤ w) :
    (∑ q ∈ Ico 1 c, f q) ≤ u+v+w := by
  rw [← sum_Ico_consecutive f (ha.trans hab) hbc,← sum_Ico_consecutive f ha hab]
  exact Nat.add_le_add (Nat.add_le_add x y) z

theorem initial8 (P r : ℕ) :
    lump P r 8 (fun p => Short.Fixed.paired p r 8 (skip p r 8)) ≤
    rate P r 8 1 + rate P r 8 2 + (1017-747)*9^14 := by
  unfold lump
  apply Finset.sup_le
  intro p hp
  have e : goal p r 8 = 747 := by rw [goal,if_neg (by simp)]; decide
  simp only [e,Short.Fixed.paired,show ¬ (8:ℕ)=10 by decide,false_and,if_false]
  exact Nat.add_le_add_right (Nat.add_le_add
    (le_sup (f:=fun x => Short.Fixed.allowance x r 8 (skip x r 8) 1) hp)
    (le_sup (f:=fun x => Short.Fixed.allowance x r 8 (skip x r 8) 2) hp)) _

theorem combined8 {P r b N j : ℕ} (eq : B 8*10^(j+3)=N) (hn : 3 ≤ N)
    (sum : (∑ q ∈ Ico 1 N, rate P r 8 q) ≤ b) :
    Front P r 8 j ≤ b+(1017-747)*9^14 := by
  have h := (add_pair (rate P r 8) N hn).trans_le sum
  rw [Front,eq]
  have u := Nat.add_le_add_right (initial8 P r) (∑ q ∈ Ico 3 N, rate P r 8 q)
  exact u.trans ((add_right_comm _ _ _).trans_le (Nat.add_le_add_right h _))

theorem block8 {P r x y z : ℕ} {f g t : ℕ → ℕ} (hs : Suitable r f)
    (t10 : ∀ i ∈ range 100, localSum 10 f i = g i)
    (t100 : ∀ i ∈ range 10, localSum 100 f i = t i)
    (h1 : total (firstBill P f) 1 15 = x)
    (h2 : total (groupBill P 10 100 10000 g) 2000 13 = y)
    (h3 : total (groupBill P 100 10 10000 t) 1000 14 = z)
    (ok : 100*(x+y+z+(1017-747)*9^14)+cap100 8*5^(3+3)*9^(13-3) < 100*(1017*9^14)) :
    Payment P r 8 := by
  have e1 := (first_bill (P:=P) (c:=8) hs).trans_eq h1
  have e2 := (group_price (P:=P) (c:=8) (a:=2000) (b:=10000) (j:=13) hs
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) t10).trans_eq h2
  have e3 := (group_price (P:=P) (c:=8) (a:=1000) (b:=10000) (j:=14) hs
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) t100).trans_eq h3
  have u := chain (a:=20000) (b:=100000) (c:=1000000) (rate P r 8)
    (by decide) (by decide) (by decide) e1 e2 e3
  have v := combined8 (j:=3) (by decide) (by decide) u
  refine Or.inl ⟨3,by decide,?_⟩
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 100 v) _).trans_lt ok

#print axioms block8
end RecordPacking.Window
