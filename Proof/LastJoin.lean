import LastRow0
import LastRow1
import LastRow2
import LastRow3
import LastRow4
import LastRow5
import LastRow6
import LastRow7
import LastRow8
import LastRow9
namespace RecordPacking.Quarter.Last
open Strips
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
theorem halves (n : ℕ) (hn : n<10) : decade n := by
  have h : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact dec0
  · exact dec1
  · exact dec2
  · exact dec3
  · exact dec4
  · exact dec5
  · exact dec6
  · exact dec7
  · exact dec8
  · exact dec9

theorem run159 : Passed 159 := by
  refine ⟨packed159, ?_⟩
  rw [batch,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨charge_ok, List.all_eq_true.mpr ?_⟩
  intro r hr
  have hi := List.mem_range.mp hr
  have z := halves (r/10) (by omega) (r%10) (Finset.mem_range.mpr (by omega))
  rwa [show 10*(r/10)+r%10=r by omega] at z

#print axioms run159

end RecordPacking.Quarter.Last
