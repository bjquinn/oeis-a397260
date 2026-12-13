import GridTable
import GridPack
namespace RecordPacking.Grid
open Finset
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

def mask (c : ℕ) : ℕ :=
  if c=4 then 316293680036838199484422815743 else
  if c=5 then 78143793020768678185470525439 else
  if c=6 then 1246408449503714850305998847 else
  if c=7 then 8693422313898301546527981567 else
  if c=8 then 3627966126570028563198975 else
  if c=9 then 3722290889269151765050163199 else
  if c=10 then 1241568005406303109795378559 else
  0

def limit (c : ℕ) : ℕ :=
  if c=4 then 22294278 else
  if c=5 then 19251614 else
  if c=6 then 16020321 else
  if c=7 then 22368089 else
  if c=8 then 19021979 else
  if c=9 then 21562726 else
  if c=10 then 18134604 else
  0

def rows (c : ℕ) := ∀ i ∈ range 100, (mask c).testBit i = true →
    check vec ((c-1)*100+i) (limit c) = true

def sectionCheck (c j : ℕ) := ∀ i ∈ range 10, (mask c).testBit (j*10+i) = true →
    check vec ((c-1)*100+(j*10+i)) (limit c) = true

theorem join_rows {c : ℕ} (pass : ∀ j < 10, sectionCheck c j) : rows c := by
  intro i hi value
  have lt := mem_range.mp hi
  have a := pass (i/10) (by omega) (i%10) (mem_range.mpr (by omega))
  rw [show i/10*10+i%10=i by omega] at a
  exact a value

theorem r4_0 : sectionCheck 4 0 := by unfold sectionCheck; decide +kernel
theorem r4_1 : sectionCheck 4 1 := by unfold sectionCheck; decide +kernel
theorem r4_2 : sectionCheck 4 2 := by unfold sectionCheck; decide +kernel
theorem r4_3 : sectionCheck 4 3 := by unfold sectionCheck; decide +kernel
theorem r4_4 : sectionCheck 4 4 := by unfold sectionCheck; decide +kernel
theorem r4_5 : sectionCheck 4 5 := by unfold sectionCheck; decide +kernel
theorem r4_6 : sectionCheck 4 6 := by unfold sectionCheck; decide +kernel
theorem r4_7 : sectionCheck 4 7 := by unfold sectionCheck; decide +kernel
theorem r4_8 : sectionCheck 4 8 := by unfold sectionCheck; decide +kernel
theorem r4_9 : sectionCheck 4 9 := by unfold sectionCheck; decide +kernel
theorem run4 : rows 4 := by
  apply join_rows
  intro j hj
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r4_0
  · exact r4_1
  · exact r4_2
  · exact r4_3
  · exact r4_4
  · exact r4_5
  · exact r4_6
  · exact r4_7
  · exact r4_8
  · exact r4_9
#print axioms run4

theorem r5_0 : sectionCheck 5 0 := by unfold sectionCheck; decide +kernel
theorem r5_1 : sectionCheck 5 1 := by unfold sectionCheck; decide +kernel
theorem r5_2 : sectionCheck 5 2 := by unfold sectionCheck; decide +kernel
theorem r5_3 : sectionCheck 5 3 := by unfold sectionCheck; decide +kernel
theorem r5_4 : sectionCheck 5 4 := by unfold sectionCheck; decide +kernel
theorem r5_5 : sectionCheck 5 5 := by unfold sectionCheck; decide +kernel
theorem r5_6 : sectionCheck 5 6 := by unfold sectionCheck; decide +kernel
theorem r5_7 : sectionCheck 5 7 := by unfold sectionCheck; decide +kernel
theorem r5_8 : sectionCheck 5 8 := by unfold sectionCheck; decide +kernel
theorem r5_9 : sectionCheck 5 9 := by unfold sectionCheck; decide +kernel
theorem run5 : rows 5 := by
  apply join_rows
  intro j hj
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r5_0
  · exact r5_1
  · exact r5_2
  · exact r5_3
  · exact r5_4
  · exact r5_5
  · exact r5_6
  · exact r5_7
  · exact r5_8
  · exact r5_9
#print axioms run5

theorem r6_0 : sectionCheck 6 0 := by unfold sectionCheck; decide +kernel
theorem r6_1 : sectionCheck 6 1 := by unfold sectionCheck; decide +kernel
theorem r6_2 : sectionCheck 6 2 := by unfold sectionCheck; decide +kernel
theorem r6_3 : sectionCheck 6 3 := by unfold sectionCheck; decide +kernel
theorem r6_4 : sectionCheck 6 4 := by unfold sectionCheck; decide +kernel
theorem r6_5 : sectionCheck 6 5 := by unfold sectionCheck; decide +kernel
theorem r6_6 : sectionCheck 6 6 := by unfold sectionCheck; decide +kernel
theorem r6_7 : sectionCheck 6 7 := by unfold sectionCheck; decide +kernel
theorem r6_8 : sectionCheck 6 8 := by unfold sectionCheck; decide +kernel
theorem r6_9 : sectionCheck 6 9 := by unfold sectionCheck; decide +kernel
theorem run6 : rows 6 := by
  apply join_rows
  intro j hj
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r6_0
  · exact r6_1
  · exact r6_2
  · exact r6_3
  · exact r6_4
  · exact r6_5
  · exact r6_6
  · exact r6_7
  · exact r6_8
  · exact r6_9
#print axioms run6

theorem r7_0 : sectionCheck 7 0 := by unfold sectionCheck; decide +kernel
theorem r7_1 : sectionCheck 7 1 := by unfold sectionCheck; decide +kernel
theorem r7_2 : sectionCheck 7 2 := by unfold sectionCheck; decide +kernel
theorem r7_3 : sectionCheck 7 3 := by unfold sectionCheck; decide +kernel
theorem r7_4 : sectionCheck 7 4 := by unfold sectionCheck; decide +kernel
theorem r7_5 : sectionCheck 7 5 := by unfold sectionCheck; decide +kernel
theorem r7_6 : sectionCheck 7 6 := by unfold sectionCheck; decide +kernel
theorem r7_7 : sectionCheck 7 7 := by unfold sectionCheck; decide +kernel
theorem r7_8 : sectionCheck 7 8 := by unfold sectionCheck; decide +kernel
theorem r7_9 : sectionCheck 7 9 := by unfold sectionCheck; decide +kernel
theorem run7 : rows 7 := by
  apply join_rows
  intro j hj
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r7_0
  · exact r7_1
  · exact r7_2
  · exact r7_3
  · exact r7_4
  · exact r7_5
  · exact r7_6
  · exact r7_7
  · exact r7_8
  · exact r7_9
#print axioms run7

theorem r8_0 : sectionCheck 8 0 := by unfold sectionCheck; decide +kernel
theorem r8_1 : sectionCheck 8 1 := by unfold sectionCheck; decide +kernel
theorem r8_2 : sectionCheck 8 2 := by unfold sectionCheck; decide +kernel
theorem r8_3 : sectionCheck 8 3 := by unfold sectionCheck; decide +kernel
theorem r8_4 : sectionCheck 8 4 := by unfold sectionCheck; decide +kernel
theorem r8_5 : sectionCheck 8 5 := by unfold sectionCheck; decide +kernel
theorem r8_6 : sectionCheck 8 6 := by unfold sectionCheck; decide +kernel
theorem r8_7 : sectionCheck 8 7 := by unfold sectionCheck; decide +kernel
theorem r8_8 : sectionCheck 8 8 := by unfold sectionCheck; decide +kernel
theorem r8_9 : sectionCheck 8 9 := by unfold sectionCheck; decide +kernel
theorem run8 : rows 8 := by
  apply join_rows
  intro j hj
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r8_0
  · exact r8_1
  · exact r8_2
  · exact r8_3
  · exact r8_4
  · exact r8_5
  · exact r8_6
  · exact r8_7
  · exact r8_8
  · exact r8_9
#print axioms run8

theorem r9_0 : sectionCheck 9 0 := by unfold sectionCheck; decide +kernel
theorem r9_1 : sectionCheck 9 1 := by unfold sectionCheck; decide +kernel
theorem r9_2 : sectionCheck 9 2 := by unfold sectionCheck; decide +kernel
theorem r9_3 : sectionCheck 9 3 := by unfold sectionCheck; decide +kernel
theorem r9_4 : sectionCheck 9 4 := by unfold sectionCheck; decide +kernel
theorem r9_5 : sectionCheck 9 5 := by unfold sectionCheck; decide +kernel
theorem r9_6 : sectionCheck 9 6 := by unfold sectionCheck; decide +kernel
theorem r9_7 : sectionCheck 9 7 := by unfold sectionCheck; decide +kernel
theorem r9_8 : sectionCheck 9 8 := by unfold sectionCheck; decide +kernel
theorem r9_9 : sectionCheck 9 9 := by unfold sectionCheck; decide +kernel
theorem run9 : rows 9 := by
  apply join_rows
  intro j hj
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r9_0
  · exact r9_1
  · exact r9_2
  · exact r9_3
  · exact r9_4
  · exact r9_5
  · exact r9_6
  · exact r9_7
  · exact r9_8
  · exact r9_9
#print axioms run9

theorem r10_0 : sectionCheck 10 0 := by unfold sectionCheck; decide +kernel
theorem r10_1 : sectionCheck 10 1 := by unfold sectionCheck; decide +kernel
theorem r10_2 : sectionCheck 10 2 := by unfold sectionCheck; decide +kernel
theorem r10_3 : sectionCheck 10 3 := by unfold sectionCheck; decide +kernel
theorem r10_4 : sectionCheck 10 4 := by unfold sectionCheck; decide +kernel
theorem r10_5 : sectionCheck 10 5 := by unfold sectionCheck; decide +kernel
theorem r10_6 : sectionCheck 10 6 := by unfold sectionCheck; decide +kernel
theorem r10_7 : sectionCheck 10 7 := by unfold sectionCheck; decide +kernel
theorem r10_8 : sectionCheck 10 8 := by unfold sectionCheck; decide +kernel
theorem r10_9 : sectionCheck 10 9 := by unfold sectionCheck; decide +kernel
theorem run10 : rows 10 := by
  apply join_rows
  intro j hj
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r10_0
  · exact r10_1
  · exact r10_2
  · exact r10_3
  · exact r10_4
  · exact r10_5
  · exact r10_6
  · exact r10_7
  · exact r10_8
  · exact r10_9
#print axioms run10

end RecordPacking.Grid
