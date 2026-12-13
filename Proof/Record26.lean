import NextA
import NextB
import NextC
import NextD
import NextSound
import Record25
namespace RecordPacking.Quarter.Next
open OMA.S_oeis_a397260

set_option maxHeartbeats 4000000 in
theorem cases80 (p : ℕ) (hl : 59 ≤ p) (hu : p < 80) : Passed p := by
  have h : p=59 ∨ p=60 ∨ p=61 ∨ p=62 ∨ p=63 ∨ p=64 ∨ p=65 ∨ p=66 ∨ p=67 ∨ p=68 ∨ p=69 ∨ p=70 ∨ p=71 ∨ p=72 ∨ p=73 ∨ p=74 ∨ p=75 ∨ p=76 ∨ p=77 ∨ p=78 ∨ p=79 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact run59
  · exact run60
  · exact run61
  · exact run62
  · exact run63
  · exact run64
  · exact run65
  · exact run66
  · exact run67
  · exact run68
  · exact run69
  · exact run70
  · exact run71
  · exact run72
  · exact run73
  · exact run74
  · exact run75
  · exact run76
  · exact run77
  · exact run78
  · exact run79

theorem below8 {m : ℕ} (hm : 0<m) (hu : m<7999998) : A m < 747*9^4 := by
  by_cases e : m<5999988
  · exact (below25 hm e).trans_le (by decide)
  have v := verified (le_of_not_gt e) (by omega) rfl (cases80 _ (by omega) (by omega))
  rwa [threshold,if_pos hu] at v

theorem record26 : IsRecord 7999998 := by
  refine ⟨by decide,?_⟩
  intro m hm h
  exact (below8 hm h).trans_le (lower_eight 5)

#print axioms below8
#print axioms record26
end RecordPacking.Quarter.Next
