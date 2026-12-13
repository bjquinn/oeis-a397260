import MixPay
import NextStrips
namespace RecordPacking.Window
open Finset Short Strips OMA.S_oeis_a397260 Short.Fixed.Frontier
open Short.Fixed.Frontier.Link

theorem variable_price {P r c x y z h d a b k N H D A E L : ℕ} {f g t : ℕ → ℕ}
    (clear : ∀ p ∈ window P, goal p r c = standard c)
    (hs : Suitable r f)
    (t10 : ∀ i ∈ range D, localSum H f i = g i)
    (tbl : ∀ i ∈ range d, localSum h f i = t i)
    (h1d : D*H=1000) (h1h : H≤128) (pos1 : 0<D)
    (left1 : A*H=20000) (right1 : E*H=100000) (aq : A≤E) (length : E≤A+2^L)
    (hd : d*h=1000) (hh : h≤128) (pos : 0<d)
    (left : a*h=100000) (right : b*h=N) (co : B c*10^(3+3)=N)
    (ab : a≤b) (size : b≤a+2^k)
    (h1 : total (firstBill P f) 1 15 = x)
    (h2 : total (groupBill P H D E g) A L = y)
    (h3 : total (groupBill P h d b t) a k = z)
    (ok : 100*(x+y+z+(1017-standard c)*9^14)+cap100 c*5^(3+3)*9^(13-3) < 100*(1017*9^14)) :
    Payment P r c := by
  have e1 := (first_bill (P:=P) (c:=c) hs).trans_eq h1
  have e2 := (group_price (P:=P) (c:=c) (a:=A) (b:=E) (j:=L) hs
    h1d h1h pos1 (by omega) aq length t10).trans_eq h2
  rw [left1,right1] at e2
  have e3 := (group_price (P:=P) (c:=c) (a:=a) (b:=b) (j:=k) hs
    hd hh pos (by omega) ab size tbl).trans_eq h3
  rw [left,right] at e3
  have hn : 100000≤N := left.symm.trans_le ((Nat.mul_le_mul_right h ab).trans_eq right)
  have u := chain (a:=20000) (b:=100000) (c:=N) (rate P r c)
    (by decide) (by decide) hn e1 e2 e3
  have v := join_any clear co (by omega) u
  refine Or.inl ⟨3,by decide,?_⟩
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 100 v) _).trans_lt ok

#print axioms variable_price
end RecordPacking.Window
