import BlockPay
import Block7997999x998
import Block7999799x998
import Block7999979x998
import Block7999997x998
import Block7999999x978

namespace RecordPacking.Window
open Finset Short Strips OMA.S_oeis_a397260 Short.Fixed.Frontier.Link

theorem paid7997999_998 : Payment 7997999 998 8 :=
  block8 (f:=w998) ⟨by decide,by decide,tab998⟩ table10_998 table100_998
    head7997999_998 mid7997999_998 fin7997999_998 (by decide)

#print axioms paid7997999_998

theorem paid7999799_998 : Payment 7999799 998 8 :=
  block8 (f:=w998) ⟨by decide,by decide,tab998⟩ table10_998 table100_998
    head7999799_998 mid7999799_998 fin7999799_998 (by decide)

#print axioms paid7999799_998

theorem paid7999979_998 : Payment 7999979 998 8 :=
  block8 (f:=w998) ⟨by decide,by decide,tab998⟩ table10_998 table100_998
    head7999979_998 mid7999979_998 fin7999979_998 (by decide)

#print axioms paid7999979_998

theorem paid7999997_998 : Payment 7999997 998 8 :=
  block8 (f:=w998) ⟨by decide,by decide,tab998⟩ table10_998 table100_998
    head7999997_998 mid7999997_998 fin7999997_998 (by decide)

#print axioms paid7999997_998

theorem paid7999999_978 : Payment 7999999 978 8 :=
  block8 (f:=w978) ⟨by decide,by decide,tab978⟩ table10_978 table100_978
    head7999999_978 mid7999999_978 fin7999999_978 (by decide)

#print axioms paid7999999_978
end RecordPacking.Window

namespace RecordPacking.Short.Fixed.Frontier.Link
open Finset OMA.S_oeis_a397260

def FortyOne : Prop :=
  ∀ x ∈ exceptional, x ≠ (7999999,798) → x ≠ (5999999,996) → x ≠ (9999999,999) →
    x ≠ (7997999,998) →
    x ≠ (7999799,998) →
    x ≠ (7999979,998) →
    x ≠ (7999997,998) →
    x ≠ (7999999,978) →
    Payment x.1 x.2 (x.1/10^6+1)

theorem restore_groups (h : FortyOne) : FortySix := by
  intro x hx a b c
  by_cases h0 : x=(7997999,998)
  · subst x
    exact RecordPacking.Window.paid7997999_998
  by_cases h1 : x=(7999799,998)
  · subst x
    exact RecordPacking.Window.paid7999799_998
  by_cases h2 : x=(7999979,998)
  · subst x
    exact RecordPacking.Window.paid7999979_998
  by_cases h3 : x=(7999997,998)
  · subst x
    exact RecordPacking.Window.paid7999997_998
  by_cases h4 : x=(7999999,978)
  · subst x
    exact RecordPacking.Window.paid7999999_978
  exact h x hx a b c h0 h1 h2 h3 h4

#print axioms restore_groups
end RecordPacking.Short.Fixed.Frontier.Link
