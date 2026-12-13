import SevenA
import SevenB
import SevenC
import SevenD
import SevenE
import Record29
import SevenSound
namespace RecordPacking.Quarter.Seven
open OMA.S_oeis_a397260

set_option maxHeartbeats 4000000 in
theorem cases60 (p : ℕ) (hl : 35 ≤ p) (hu : p < 60) : Passed p := by
  have h : p=35 ∨ p=36 ∨ p=37 ∨ p=38 ∨ p=39 ∨ p=40 ∨ p=41 ∨ p=42 ∨ p=43 ∨ p=44 ∨ p=45 ∨ p=46 ∨ p=47 ∨ p=48 ∨ p=49 ∨ p=50 ∨ p=51 ∨ p=52 ∨ p=53 ∨ p=54 ∨ p=55 ∨ p=56 ∨ p=57 ∨ p=58 ∨ p=59 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact run35
  · exact run36
  · exact run37
  · exact run38
  · exact run39
  · exact run40
  · exact run41
  · exact run42
  · exact run43
  · exact run44
  · exact run45
  · exact run46
  · exact run47
  · exact run48
  · exact run49
  · exact run50
  · exact run51
  · exact run52
  · exact run53
  · exact run54
  · exact run55
  · exact run56
  · exact run57
  · exact run58
  · exact run59

theorem below30 {m : ℕ} (hm : 0<m) (lt : m < 59999988) : A m < 582*9^5 := by
  by_cases h : m < 35900000
  · exact Grid.seven (l:=0) hm h
  have v := verified (le_of_not_gt h) (by omega) rfl (cases60 _ (by omega) (by omega))
  rwa [threshold,if_pos lt] at v

theorem record30 : IsRecord 59999988 := by
  refine ⟨by decide,?_⟩
  intro m hm h
  exact (below30 hm h).trans_le (lower_six 5)

#print axioms below30
#print axioms record30
end RecordPacking.Quarter.Seven
