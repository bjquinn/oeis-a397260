import MixPay
import AuditGroups
import Block9799999x996
import Block9899999x988
import Block9999999x796
import Block7979999x998

namespace RecordPacking.Window
open Finset Short Strips OMA.S_oeis_a397260 Short.Fixed.Frontier.Link

theorem paid9799999_996 : Payment 9799999 996 10 := by
  refine any_price (N:=1000000) (f:=w996) ?_ ⟨by decide,by decide,tab996⟩ table10_996 table100_996
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    head9799999_996 mid9799999_996 fin9799999_996 (by decide)
  intro p _
  rw [goal, if_neg (by simp)]
#print axioms paid9799999_996

theorem paid9899999_988 : Payment 9899999 988 10 := by
  refine any_price (N:=1000000) (f:=w988) ?_ ⟨by decide,by decide,tab988⟩ table10_988 table100_988
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    head9899999_988 mid9899999_988 fin9899999_988 (by decide)
  intro p _
  rw [goal, if_neg (by simp)]
#print axioms paid9899999_988

theorem paid9999999_796 : Payment 9999999 796 10 := by
  refine any_price (N:=1000000) (f:=w796) ?_ ⟨by decide,by decide,tab796⟩ table10_796 table50_796
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    head9999999_796 mid9999999_796 fin9999999_796 (by decide)
  intro p _
  rw [goal, if_neg (by simp)]
#print axioms paid9999999_796

theorem paid7979999_998 : Payment 7979999 998 8 := by
  refine any_price (N:=1000000) (f:=w998) ?_ ⟨by decide,by decide,tab998⟩ table10_998 table20_998
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    head7979999_998 mid7979999_998 fin7979999_998 (by decide)
  intro p _
  rw [goal, if_neg (by simp)]
#print axioms paid7979999_998
end RecordPacking.Window

namespace RecordPacking.Short.Fixed.Frontier.Link
open Finset OMA.S_oeis_a397260

def ThirtySeven : Prop :=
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
    Payment x.1 x.2 (x.1/10^6+1)

theorem restore_mix (h : ThirtySeven) : FortyOne := by
  intro x hx a b c d e f g i
  by_cases h0 : x=(9799999,996)
  · subst x
    exact RecordPacking.Window.paid9799999_996
  by_cases h1 : x=(9899999,988)
  · subst x
    exact RecordPacking.Window.paid9899999_988
  by_cases h2 : x=(9999999,796)
  · subst x
    exact RecordPacking.Window.paid9999999_796
  by_cases h3 : x=(7979999,998)
  · subst x
    exact RecordPacking.Window.paid7979999_998
  exact h x hx a b c d e f g i h0 h1 h2 h3

#print axioms restore_mix
end RecordPacking.Short.Fixed.Frontier.Link
