import Record36
import Primes10x5
import Primes14x0
import Primes15x0
namespace RecordPacking.Finite
open Finset OMA.S_oeis_a397260 Short Short.Fixed.Frontier Short.Fixed.Frontier.Link
open Thin Pratt
set_option maxHeartbeats 2600000


theorem seg10 : Seg 8 10 := checked_eight (by decide) stripe10_9 all10
theorem seg14 : Seg 8 14 := checked_eight (by decide) stripe14_13 all14
theorem seg15 : Seg 8 15 := checked_eight (by decide) stripe15_14 all15

theorem until16 {m : ℕ} (hm : 0<m) (hi : m<1500000000) : A m < needed 8 m * 9^6 := by
  by_cases a : m<900000000
  · exact until10 hm a
  by_cases b : m<1000000000
  · exact seg10 m (by omega) b (by omega)
  by_cases d : m<1100000000
  · exact interval (c:=11) (by decide) (by decide) thin11 m (by omega) d (by omega)
  by_cases e : m<1200000000
  · exact seg12 m (by omega) e (by omega)
  by_cases f : m<1300000000
  · exact interval (c:=13) (by decide) (by decide) thin13 m (by omega) f (by omega)
  by_cases g : m<1400000000
  · exact seg14 m (by omega) g (by omega)
  exact seg15 m (by omega) hi (by omega)

theorem record37 : IsRecord 999999996 := by
  refine ⟨by decide,?_⟩
  intro m hm hi
  have h := until16 hm (by omega)
  apply lt_of_lt_of_le _ (lower_four 7)
  unfold needed at h
  split_ifs at h <;> omega

theorem record38 : IsRecord 999999998 := by
  refine ⟨by decide,?_⟩
  intro m hm hi
  have h := until16 hm (by omega)
  apply lt_of_lt_of_le _ (lower_two 8)
  unfold needed at h
  split_ifs at h <;> omega

#print axioms record37
#print axioms record38
end RecordPacking.Finite