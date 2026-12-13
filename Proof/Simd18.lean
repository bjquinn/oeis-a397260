import SimdSeven
import AuditFast


namespace RecordPacking.Short.Fixed.Frontier.Link
open Finset OMA.S_oeis_a397260

def Eighteen : Prop :=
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
    x ≠ (7799999,998) →
    x ≠ (9989999,998) →
    x ≠ (9998999,998) →
    x ≠ (9999899,998) →
    x ≠ (9999989,998) →
    x ≠ (5999999,976) →
    x ≠ (5999999,988) →
    x ≠ (5999999,998) →
    x ≠ (7999999,976) →
    x ≠ (9999999,976) →
    x ≠ (15999999,992) →
    x ≠ (15999999,998) →
    Payment x.1 x.2 (x.1/10^6+1)

theorem restore_Eighteen (h : Eighteen) : TwentyFive := by
  intro x hx e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23
  by_cases h0 : x=(5999999,976)
  · subst x
    exact RecordPacking.Simd.paid5999999_976
  by_cases h1 : x=(5999999,988)
  · subst x
    exact RecordPacking.Simd.paid5999999_988
  by_cases h2 : x=(5999999,998)
  · subst x
    exact RecordPacking.Simd.paid5999999_998
  by_cases h3 : x=(7999999,976)
  · subst x
    exact RecordPacking.Simd.paid7999999_976
  by_cases h4 : x=(9999999,976)
  · subst x
    exact RecordPacking.Simd.paid9999999_976
  by_cases h5 : x=(15999999,992)
  · subst x
    exact RecordPacking.Simd.paid15999999_992
  by_cases h6 : x=(15999999,998)
  · subst x
    exact RecordPacking.Simd.paid15999999_998
  exact h x hx e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 h0 h1 h2 h3 h4 h5 h6

#print axioms restore_Eighteen
end RecordPacking.Short.Fixed.Frontier.Link
