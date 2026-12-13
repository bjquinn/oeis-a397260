import NextE
import NextF
import NextG
import NextH
import NextI
import Record26
namespace RecordPacking.Quarter.Next
open OMA.S_oeis_a397260

set_option maxHeartbeats 4000000 in
theorem cases100 (p : ℕ) (hl : 80 ≤ p) (hu : p < 100) : Passed p := by
  have h : p=80 ∨ p=81 ∨ p=82 ∨ p=83 ∨ p=84 ∨ p=85 ∨ p=86 ∨ p=87 ∨ p=88 ∨ p=89 ∨ p=90 ∨ p=91 ∨ p=92 ∨ p=93 ∨ p=94 ∨ p=95 ∨ p=96 ∨ p=97 ∨ p=98 ∨ p=99 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact run80
  · exact run81
  · exact run82
  · exact run83
  · exact run84
  · exact run85
  · exact run86
  · exact run87
  · exact run88
  · exact run89
  · exact run90
  · exact run91
  · exact run92
  · exact run93
  · exact run94
  · exact run95
  · exact run96
  · exact run97
  · exact run98
  · exact run99

theorem through10 {m : ℕ} (low : 5999988 ≤ m) (hu : m < 10000000) : A m < threshold m := by
  by_cases h : m < 8000000
  · exact verified low (by omega) rfl (cases80 _ (by omega) (by omega))
  exact verified low (by omega) rfl (cases100 _ (by omega) (by omega))

theorem below10 {m : ℕ} (hm : 0<m) (hu : m<9999996) : A m < 846*9^4 := by
  by_cases h : m<7999998
  · exact (below8 hm h).trans_le (by decide)
  have v := through10 (m:=m) (by omega) (by omega)
  rwa [threshold,if_neg h,if_pos hu] at v

theorem record27 : IsRecord 9999996 := by
  refine ⟨by decide,?_⟩
  intro m hm h
  exact (below10 hm h).trans_le (lower_four 5)

theorem record28 : IsRecord 9999998 := by
  refine ⟨by decide,?_⟩
  intro m hm h
  apply lt_of_lt_of_le _ (lower_two 6)
  by_cases u : m<9999996
  · exact (below10 hm u).trans_le (by decide)
  have v := through10 (m:=m) (by omega) (by omega)
  rw [threshold,if_neg (by omega),if_neg u,if_pos h] at v
  exact v

#print axioms through10
#print axioms record27
#print axioms record28
end RecordPacking.Quarter.Next
