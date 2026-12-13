import NextPay
import AuditMix
import Block7999999x988
import Block15599999x996
import Block15959999x996
import Block15979999x996
import Block9999998x998
import Block9999999x898
import Block15999999x796

namespace RecordPacking.Window
open Finset Short Strips OMA.S_oeis_a397260 Short.Fixed.Frontier.Link

theorem paid7999999_988 : Payment 7999999 988 8 := by
  refine variable_price (N:=1000000) (f:=w988) ?_ ⟨by decide,by decide,tab988⟩ table5_988 table20_988
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    head7999999_988 mid7999999_988 fin7999999_988 (by decide)
  intro p hp
  rw [goal, if_neg (by simp)]
#print axioms paid7999999_988

theorem paid15599999_996 : Payment 15599999 996 16 := by
  refine variable_price (N:=2000000) (f:=w996) ?_ ⟨by decide,by decide,tab996⟩ table5_996 table20_996
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    head15599999_996 mid15599999_996 fin15599999_996 (by decide)
  intro p hp
  rw [goal, if_neg (by simp)]
#print axioms paid15599999_996

theorem paid15959999_996 : Payment 15959999 996 16 := by
  refine variable_price (N:=2000000) (f:=w996) ?_ ⟨by decide,by decide,tab996⟩ table2_996 table20_996
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    head15959999_996 mid15959999_996 fin15959999_996 (by decide)
  intro p hp
  rw [goal, if_neg (by simp)]
#print axioms paid15959999_996

theorem paid15979999_996 : Payment 15979999 996 16 := by
  refine variable_price (N:=2000000) (f:=w996) ?_ ⟨by decide,by decide,tab996⟩ table5_996 table50_996
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    head15979999_996 mid15979999_996 fin15979999_996 (by decide)
  intro p hp
  rw [goal, if_neg (by simp)]
#print axioms paid15979999_996

theorem paid9999998_998 : Payment 9999998 998 10 := by
  refine variable_price (N:=1000000) (f:=w998) ?_ ⟨by decide,by decide,tab998⟩ table2_998 table10_998
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    head9999998_998 mid9999998_998 fin9999998_998 (by decide)
  intro p hp
  have upper := (mem_Ico.mp hp).2
  have ne : p ≠ lastP := by unfold lastP; omega
  rw [goal, if_neg (by simp [ne])]
#print axioms paid9999998_998

theorem paid9999999_898 : Payment 9999999 898 10 := by
  refine variable_price (N:=1000000) (f:=w898) ?_ ⟨by decide,by decide,tab898⟩ table2_898 table10_898
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    head9999999_898 mid9999999_898 fin9999999_898 (by decide)
  intro p hp
  rw [goal, if_neg (by simp)]
#print axioms paid9999999_898

theorem paid15999999_796 : Payment 15999999 796 16 := by
  refine variable_price (N:=2000000) (f:=w796) ?_ ⟨by decide,by decide,tab796⟩ table2_796 table10_796
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    head15999999_796 mid15999999_796 fin15999999_796 (by decide)
  intro p hp
  rw [goal, if_neg (by simp)]
#print axioms paid15999999_796
end RecordPacking.Window

namespace RecordPacking.Short.Fixed.Frontier.Link
open Finset OMA.S_oeis_a397260

def Thirty : Prop :=
  ∀ x ∈ exceptional, x ≠ (7999999,798) → x ≠ (5999999,996) → x ≠ (9999999,999) →
    x ≠ (7997999,998) →
    x ≠ (7999799,998) →
    x ≠ (7999979,998) →
    x ≠ (7999997,998) →
    x ≠ (7999999,978) →
    x ≠ (9799999,996) →
    x ≠ (9899999,988) →
    x ≠ (9999999,796) →
    x ≠ (7979999,998) →
    x ≠ (7999999,988) →
    x ≠ (15599999,996) →
    x ≠ (15959999,996) →
    x ≠ (15979999,996) →
    x ≠ (9999998,998) →
    x ≠ (9999999,898) →
    x ≠ (15999999,796) →
    Payment x.1 x.2 (x.1/10^6+1)

theorem restore_Thirty (h : Thirty) : ThirtySeven := by
  intro x hx e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  by_cases h0 : x=(7999999,988)
  · subst x
    exact RecordPacking.Window.paid7999999_988
  by_cases h1 : x=(15599999,996)
  · subst x
    exact RecordPacking.Window.paid15599999_996
  by_cases h2 : x=(15959999,996)
  · subst x
    exact RecordPacking.Window.paid15959999_996
  by_cases h3 : x=(15979999,996)
  · subst x
    exact RecordPacking.Window.paid15979999_996
  by_cases h4 : x=(9999998,998)
  · subst x
    exact RecordPacking.Window.paid9999998_998
  by_cases h5 : x=(9999999,898)
  · subst x
    exact RecordPacking.Window.paid9999999_898
  by_cases h6 : x=(15999999,796)
  · subst x
    exact RecordPacking.Window.paid15999999_796
  exact h x hx e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 h0 h1 h2 h3 h4 h5 h6

#print axioms restore_Thirty
end RecordPacking.Short.Fixed.Frontier.Link
