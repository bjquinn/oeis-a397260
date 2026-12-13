import SimdFive
import AuditNext


namespace RecordPacking.Short.Fixed.Frontier.Link
open Finset OMA.S_oeis_a397260

def TwentyFive : Prop :=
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
    Payment x.1 x.2 (x.1/10^6+1)

theorem restore_TwentyFive (h : TwentyFive) : Thirty := by
  intro x hx e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18
  by_cases h0 : x=(7799999,998)
  · subst x
    exact RecordPacking.Simd.paid7799999_998
  by_cases h1 : x=(9989999,998)
  · subst x
    exact RecordPacking.Simd.paid9989999_998
  by_cases h2 : x=(9998999,998)
  · subst x
    exact RecordPacking.Simd.paid9998999_998
  by_cases h3 : x=(9999899,998)
  · subst x
    exact RecordPacking.Simd.paid9999899_998
  by_cases h4 : x=(9999989,998)
  · subst x
    exact RecordPacking.Simd.paid9999989_998
  exact h x hx e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 h0 h1 h2 h3 h4

#print axioms restore_TwentyFive
end RecordPacking.Short.Fixed.Frontier.Link
