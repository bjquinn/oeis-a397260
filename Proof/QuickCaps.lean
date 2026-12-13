import SimdQuick
import SimdSeven
namespace RecordPacking.Simd
open Window Short Short.Fixed.Frontier Short.Fixed.Frontier.Link OMA.S_oeis_a397260 Finset Strips
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

theorem cap996 : ∀ i < 1000, w996 i ≤ 1024 := by
  intro i _
  unfold w996 extract
  omega
theorem cap798 : ∀ i < 1000, weight i ≤ 1024 := by
  intro i _
  unfold weight extract
  omega
theorem cap978 : ∀ i < 1000, w978 i ≤ 1024 := by
  intro i _
  unfold w978 extract
  omega
theorem safe798 : Safe 798 weight := by
  intro q y hy e
  exact Window.suffix (a:=q%1000) (by omega) hy (by rw [Nat.mod_mul_mod]; exact e)
#print axioms cap996
#print axioms safe798
end RecordPacking.Simd
