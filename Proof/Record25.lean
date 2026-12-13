import BudgetSound
import BudgetA
import BudgetB
import BudgetC
import BudgetD
import SmallRange

namespace RecordPacking.Quarter
open Finset OMA.S_oeis_a397260

theorem all_runs (p : ℕ) (hl : 38 ≤ p) (hu : p<60) : Passed p := by
  have h : p=38 ∨ p=39 ∨ p=40 ∨ p=41 ∨ p=42 ∨ p=43 ∨ p=44 ∨ p=45 ∨ p=46 ∨ p=47 ∨ p=48 ∨ p=49 ∨ p=50 ∨ p=51 ∨ p=52 ∨ p=53 ∨ p=54 ∨ p=55 ∨ p=56 ∨ p=57 ∨ p=58 ∨ p=59 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

theorem below25 {m : ℕ} (hm : 0 < m) (lt : m < 5999988) : A m < 582*9^4 := by
  by_cases h : m < 3800000
  · exact Grid.six hm h
  exact verified (by omega) lt rfl (all_runs _ (by omega) (by omega))

theorem record25 : IsRecord 5999988 := by
  refine ⟨by decide,?_⟩
  intro m hm lt
  exact (below25 hm lt).trans_le (lower_six 4)

#print axioms below25
#print axioms record25
end RecordPacking.Quarter
