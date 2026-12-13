import BlockPay
namespace RecordPacking.Window
open Finset Short Strips OMA.S_oeis_a397260 Short.Fixed.Frontier
open Short.Fixed.Frontier.Link

theorem first_pair {P r c : ℕ} (ok : ∀ p ∈ window P, goal p r c = standard c) :
    lump P r c (fun p => Short.Fixed.paired p r c (skip p r c)) ≤
    rate P r c 1 + rate P r c 2 + (1017-standard c)*9^14 := by
  unfold lump
  apply Finset.sup_le
  intro p hp
  dsimp only
  rw [ok p hp]
  apply Nat.add_le_add_right
  have a : Short.Fixed.allowance p r c (skip p r c) 1 ≤ rate P r c 1 :=
    le_sup (f:=fun x => Short.Fixed.allowance x r c (skip x r c) 1) hp
  have b : Short.Fixed.allowance p r c (skip p r c) 2 ≤ rate P r c 2 :=
    le_sup (f:=fun x => Short.Fixed.allowance x r c (skip x r c) 2) hp
  unfold Short.Fixed.paired
  dsimp only
  split
  · exact (min_le_left _ _).trans (Nat.add_le_add a b)
  · exact Nat.add_le_add a b

theorem join_any {P r c b N j : ℕ} (ok : ∀ p ∈ window P, goal p r c = standard c)
    (eq : B c*10^(j+3)=N) (hn : 3 ≤ N)
    (sum : (∑ q ∈ Ico 1 N, rate P r c q) ≤ b) :
    Front P r c j ≤ b+(1017-standard c)*9^14 := by
  have h := (add_pair (rate P r c) N hn).trans_le sum
  rw [Front,eq]
  have u := Nat.add_le_add_right (first_pair ok) (∑ q ∈ Ico 3 N, rate P r c q)
  exact u.trans ((add_right_comm _ _ _).trans_le (Nat.add_le_add_right h _))

theorem any_price {P r c x y z h d a b k N : ℕ} {f g t : ℕ → ℕ}
    (clear : ∀ p ∈ window P, goal p r c = standard c)
    (hs : Suitable r f)
    (t10 : ∀ i ∈ range 100, localSum 10 f i = g i)
    (tbl : ∀ i ∈ range d, localSum h f i = t i)
    (hd : d*h=1000) (hh : h≤128) (pos : 0<d)
    (left : a*h=100000) (right : b*h=N) (co : B c*10^(3+3)=N)
    (ab : a≤b) (size : b≤a+2^k)
    (h1 : total (firstBill P f) 1 15 = x)
    (h2 : total (groupBill P 10 100 10000 g) 2000 13 = y)
    (h3 : total (groupBill P h d b t) a k = z)
    (ok : 100*(x+y+z+(1017-standard c)*9^14)+cap100 c*5^(3+3)*9^(13-3) < 100*(1017*9^14)) :
    Payment P r c := by
  have e1 := (first_bill (P:=P) (c:=c) hs).trans_eq h1
  have e2 := (group_price (P:=P) (c:=c) (a:=2000) (b:=10000) (j:=13) hs
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) t10).trans_eq h2
  have e3 := (group_price (P:=P) (c:=c) (a:=a) (b:=b) (j:=k) hs
    hd hh pos (by omega) ab size tbl).trans_eq h3
  rw [left,right] at e3
  have hn : 100000≤N := left.symm.trans_le ((Nat.mul_le_mul_right h ab).trans_eq right)
  have u := chain (a:=20000) (b:=100000) (c:=N) (rate P r c)
    (by decide) (by decide) hn e1 e2 e3
  have v := join_any clear co (by omega) u
  refine Or.inl ⟨3,by decide,?_⟩
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 100 v) _).trans_lt ok

#print axioms any_price
end RecordPacking.Window
