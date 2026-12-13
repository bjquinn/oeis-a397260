import DecimalLift
import RibbonFinal
namespace RecordPacking.Short.Fixed.Frontier
open Finset OMA.S_oeis_a397260 RecordPacking.Inner

def exceptional : List (ℕ × ℕ) :=
  [(5999999,976),(5999999,988),(5999999,996),(5999999,998),
   (7799999,998),(7979999,998),(7997999,998),(7999799,998),
   (7999979,998),(7999997,998),(7999999,798),(7999999,976),
   (7999999,978),(7999999,988),(7999999,996),(7999999,998),
   (8999999,988),(8999999,998),(9799999,996),(9799999,998),
   (9899999,988),(9899999,998),(9979999,998),(9989999,998),
   (9997999,998),(9998999,998),(9999799,998),(9999899,998),
   (9999979,998),(9999989,998),(9999997,998),(9999998,998),
   (9999999,796),(9999999,798),(9999999,898),(9999999,976),
   (9999999,978),(9999999,988),(9999999,996),(9999999,998),
   (9999999,999),(15599999,996),(15959999,996),(15979999,996),
   (15999999,796),(15999999,976),(15999999,992),(15999999,996),
   (15999999,998)]

def boundary : List (ℕ × ℕ × ℕ) :=
  [(6,11,747),(6,10,747),(6,9,747),(6,8,747),
   (6,7,747),(6,6,747),(6,5,747),(6,4,747),
   (6,3,747),(6,2,747),(6,1,747),(6,0,747),
   (8,1,846),(8,0,846),(10,3,972),(10,2,972),
   (10,1,1017),(10,0,1017)]

def excluded (c : ℕ) := if c=6 then 12 else if c=8 then 2 else if c=10 ∨ c=16 then 4 else 0
def standard (c : ℕ) := if c ≤ 6 then 582 else if c ≤ 8 then 747 else if c ≤ 10 then 846 else 1017
def nextCost (c e : ℕ) := if c=10 ∧ 2 ≤ e then 972 else standard (c+1)

theorem ordinary_count : exceptional.length=49 ∧ exceptional.Nodup ∧
    ∀ x ∈ exceptional, 3*10^6 ≤ x.1 ∧ x.1 < 16*10^6 ∧ x.2 < 1000 := by decide +kernel

theorem offsets : boundary.length=18 ∧ boundary.Nodup ∧
    ∀ c ∈ Icc 4 15, ∀ e ∈ range (excluded c), (c,e,nextCost c e) ∈ boundary := by decide +kernel

def len (L q : ℕ) := min (Nat.log 10 q + 1) (L-3)

/-- One earlier prefix comparison without any middle-digit overlap. -/
def Cheap (P r c T : ℕ) : Prop :=
  ∃ a ≤ 6, ∃ L ≤ 14-a, ∃ j ≤ 2, ∃ t ≤ 14, t+j+3=L+a ∧ 2 ≤ L+a ∧
    let p := P/10^(6-a)
    let Q := B c*10^(j+3)
    (p+1)*10^L ≤ 10^16 ∧ Q ≤ 200000 ∧
    (∀ q ∈ Ico 1 Q, Wide p L (len L) q) ∧
    4*9^5*charge (Ico 1 Q) (upper p L (len L)) (weights r) +
      (4*Short.top c+5*Short.full c)*5^j*9^t < 4*9^5*(T*9^(L+a-2))

theorem cheap_ok {c m P r T l : ℕ} (hc : c ∈ Ico 2 17)
    (hm : 0 < m) (hu : m < c*10^(15+l)) (hp : P=m/10^(9+l)) (hr : r=m%1000)
    (low : Cheap P r c T) : A m < T*9^(13+l) := by
  obtain ⟨a,ha,L,hL,j,_,t,_,ht,hh,lim,qb,hw,cmp⟩ := low
  let h := 15+l-(L+a)
  have step : L+h=9+l+(6-a) := by unfold h; omega
  have steps : t+h+j+3=15+l := by unfold h; omega
  have pp : P/10^(6-a)=m/10^(L+h) := by rw [hp,step,Nat.div_div_eq_div_mul,← pow_add]
  have sz := bins_le (p:=P/10^(6-a)) (L:=L) (Q:=B c*10^(j+3)) (len L) lim qb
  rw [filter_eq_self.mpr hw] at sz
  have a1 := lift_prefix (t:=t) (j:=j) (T:=T*9^(L+a-2)) (len L) hc hm pp hr
    (by rwa [steps]) hw sz cmp
  rwa [mul_assoc,← pow_add,show L+a-2+h=13+l by unfold h; omega] at a1

#print axioms ordinary_count
#print axioms offsets
#print axioms cheap_ok
end RecordPacking.Short.Fixed.Frontier
