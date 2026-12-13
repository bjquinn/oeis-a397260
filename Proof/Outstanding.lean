import Simd18
namespace RecordPacking.Short.Fixed.Frontier.Link
open Finset OMA.S_oeis_a397260
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem outstanding : 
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
    x = (7999999,996) ∨
    x = (7999999,998) ∨
    x = (8999999,988) ∨
    x = (8999999,998) ∨
    x = (9899999,998) ∨
    x = (9999999,996) ∨
    x = (9999999,798) ∨
    x = (9999999,978) ∨
    x = (9999999,988) ∨
    x = (9999999,998) ∨
    x = (15999999,976) ∨
    x = (15999999,996) ∨
    x = (9799999,998) ∨
    x = (9979999,998) ∨
    x = (9997999,998) ∨
    x = (9999799,998) ∨
    x = (9999979,998) ∨
    x = (9999997,998) := by
  intro x hx e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30
  simp only [exceptional,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact (e24 h).elim
  · exact (e25 h).elim
  · exact (e1 h).elim
  · exact (e26 h).elim
  · exact (e19 h).elim
  · exact (e11 h).elim
  · exact (e3 h).elim
  · exact (e4 h).elim
  · exact (e5 h).elim
  · exact (e6 h).elim
  · exact (e0 h).elim
  · exact (e27 h).elim
  · exact (e7 h).elim
  · exact (e12 h).elim
  · exact (Or.inl h)
  · exact (Or.inr (Or.inl h))
  · exact (Or.inr (Or.inr (Or.inl h)))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact (e8 h).elim
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
  · exact (e9 h).elim
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
  · exact (e20 h).elim
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))
  · exact (e21 h).elim
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))
  · exact (e22 h).elim
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))
  · exact (e23 h).elim
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h))))))))))))))))))
  · exact (e16 h).elim
  · exact (e10 h).elim
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact (e17 h).elim
  · exact (e28 h).elim
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
  · exact (e2 h).elim
  · exact (e13 h).elim
  · exact (e14 h).elim
  · exact (e15 h).elim
  · exact (e18 h).elim
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
  · exact (e29 h).elim
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
  · exact (e30 h).elim

#print axioms outstanding
end RecordPacking.Short.Fixed.Frontier.Link
