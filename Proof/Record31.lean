import SevenF
import SevenG
import SevenH
import SevenI
import Record30
namespace RecordPacking.Quarter.Seven
open OMA.S_oeis_a397260

set_option maxHeartbeats 4000000 in
theorem cases80 (p : ℕ) (hl : 60 ≤ p) (hu : p < 80) : Passed p := by
  have h : p=60 ∨ p=61 ∨ p=62 ∨ p=63 ∨ p=64 ∨ p=65 ∨ p=66 ∨ p=67 ∨ p=68 ∨ p=69 ∨ p=70 ∨ p=71 ∨ p=72 ∨ p=73 ∨ p=74 ∨ p=75 ∨ p=76 ∨ p=77 ∨ p=78 ∨ p=79 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

theorem through8 {m : ℕ} (low : 35900000 ≤ m) (hu : m < 80000000) : A m < threshold m := by
  by_cases h : m < 60000000
  · exact verified low (by omega) rfl (cases60 _ (by omega) (by omega))
  exact verified low (by omega) rfl (cases80 _ (by omega) (by omega))

theorem below8 {m : ℕ} (hm : 0<m) (hu : m<79999998) : A m < 747*9^5 := by
  by_cases h : m<59999988
  · exact (below30 hm h).trans_le (by decide)
  have v := through8 (m:=m) (by omega) (by omega)
  rwa [threshold,if_neg h,if_pos hu] at v

theorem record31 : IsRecord 79999998 := by
  refine ⟨by decide,?_⟩
  intro m hm h
  exact (below8 hm h).trans_le (lower_eight 6)

#print axioms through8
#print axioms record31
end RecordPacking.Quarter.Seven
