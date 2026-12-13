import Record35
import Primes8x1
import Primes9x0
namespace RecordPacking.Finite
open Finset OMA.S_oeis_a397260 Short Short.Fixed.Frontier Short.Fixed.Frontier.Link
open Thin Pratt
set_option maxHeartbeats 2600000


theorem seg8 : Seg 8 8 := checked_eight (by decide) stripe8_7 all8
theorem seg9 : Seg 8 9 := checked_eight (by decide) stripe9_8 all9

theorem until10 {m : ℕ} (hm : 0<m) (hi : m<900000000) : A m < needed 8 m * 9^6 := by
  by_cases a : m<700000000
  · exact until8 hm a
  by_cases b : m<800000000
  · exact seg8 m (by omega) b (by omega)
  exact seg9 m (by omega) hi (by omega)

theorem record36 : IsRecord 799999998 := by
  refine ⟨by decide,?_⟩
  intro m hm hi
  have h := until10 hm (by omega)
  apply lt_of_lt_of_le _ (lower_eight 7)
  unfold needed at h
  split_ifs at h <;> omega

#print axioms record36
end RecordPacking.Finite