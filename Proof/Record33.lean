import SevenJ
import SevenK
import SevenL
import SevenM
import SevenN
import SevenO
import Record31
namespace RecordPacking.Quarter.Seven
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

theorem through10 {m : ℕ} (low : 35900000 ≤ m) (hu : m < 100000000) : A m < threshold m := by
  by_cases h : m < 80000000
  · exact through8 low h
  exact verified low (by omega) rfl (cases100 _ (by omega) (by omega))

theorem below10 {m : ℕ} (hm : 0<m) (hu : m<99999996) : A m < 846*9^5 := by
  by_cases h : m<79999998
  · exact (below8 hm h).trans_le (by decide)
  have v := through10 (m:=m) (by omega) (by omega)
  rwa [threshold,if_neg (by omega),if_neg h,if_pos hu] at v

theorem record32 : IsRecord 99999996 := by
  refine ⟨by decide,?_⟩
  intro m hm h
  exact (below10 hm h).trans_le (lower_four 6)

theorem record33 : IsRecord 99999998 := by
  refine ⟨by decide,?_⟩
  intro m hm h
  apply lt_of_lt_of_le _ (lower_two 7)
  by_cases u : m<99999996
  · exact (below10 hm u).trans_le (by decide)
  have v := through10 (m:=m) (by omega) (by omega)
  rw [threshold,if_neg (by omega),if_neg (by omega),if_neg u,if_pos h] at v
  exact v

#print axioms through10
#print axioms record32
#print axioms record33
end RecordPacking.Quarter.Seven
