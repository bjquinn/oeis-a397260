import LastParts
namespace RecordPacking.Quarter.Last
open Strips
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
theorem row90 : checkRow 159 90 packed159 = true := by decide +kernel
theorem row91 : checkRow 159 91 packed159 = true := by decide +kernel
theorem row92 : checkRow 159 92 packed159 = true := by decide +kernel
theorem row93 : checkRow 159 93 packed159 = true := by decide +kernel
theorem row94 : checkRow 159 94 packed159 = true := by decide +kernel
theorem row95 : checkRow 159 95 packed159 = true := by decide +kernel
theorem step1590_96 : Branch 1590 3 96 := by unfold Branch; decide +kernel
theorem step1591_96 : Branch 1591 3 96 := by unfold Branch; decide +kernel
theorem step1592_96 : Branch 1592 3 96 := by unfold Branch; decide +kernel
theorem step1593_96 : Branch 1593 3 96 := by unfold Branch; decide +kernel
theorem step1594_96 : Branch 1594 3 96 := by unfold Branch; decide +kernel
theorem step1595_96 : Branch 1595 3 96 := by unfold Branch; decide +kernel
theorem step1596_96 : Branch 1596 3 96 := by unfold Branch; decide +kernel
theorem step1597_96 : Branch 1597 3 96 := by unfold Branch; decide +kernel
theorem step1598_96 : Branch 1598 3 96 := by unfold Branch; decide +kernel
theorem step15990_96 : Branch 15990 2 96 := by unfold Branch; decide +kernel
theorem step15991_96 : Branch 15991 2 96 := by unfold Branch; decide +kernel
theorem step15992_96 : Branch 15992 2 96 := by unfold Branch; decide +kernel
theorem step15993_96 : Branch 15993 2 96 := by unfold Branch; decide +kernel
theorem step15994_96 : Branch 15994 2 96 := by unfold Branch; decide +kernel
theorem step15995_96 : Branch 15995 2 96 := by unfold Branch; decide +kernel
theorem step15996_96 : Branch 15996 2 96 := by unfold Branch; decide +kernel
theorem step15997_96 : Branch 15997 2 96 := by unfold Branch; decide +kernel
theorem step15998_96 : Branch 15998 2 96 := by unfold Branch; decide +kernel
theorem step159990_96 : Branch 159990 1 96 := by unfold Branch; decide +kernel
theorem step159991_96 : Branch 159991 1 96 := by unfold Branch; decide +kernel
theorem step159992_96 : Branch 159992 1 96 := by unfold Branch; decide +kernel
theorem step159993_96 : Branch 159993 1 96 := by unfold Branch; decide +kernel
theorem step159994_96 : Branch 159994 1 96 := by unfold Branch; decide +kernel
theorem step159995_96 : Branch 159995 1 96 := by unfold Branch; decide +kernel
theorem step159996_96 : Branch 159996 1 96 := by unfold Branch; decide +kernel
theorem step159997_96 : Branch 159997 1 96 := by unfold Branch; decide +kernel
theorem step159998_96 : Branch 159998 1 96 := by unfold Branch; decide +kernel
theorem step159999_96 : Branch 159999 1 96 := by unfold Branch; decide +kernel
theorem step15999_96 : Branch 15999 2 96 := by
  apply join
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact step159990_96
  · exact step159991_96
  · exact step159992_96
  · exact step159993_96
  · exact step159994_96
  · exact step159995_96
  · exact step159996_96
  · exact step159997_96
  · exact step159998_96
  · exact step159999_96
theorem step1599_96 : Branch 1599 3 96 := by
  apply join
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact step15990_96
  · exact step15991_96
  · exact step15992_96
  · exact step15993_96
  · exact step15994_96
  · exact step15995_96
  · exact step15996_96
  · exact step15997_96
  · exact step15998_96
  · exact step15999_96
theorem row96 : checkRow 159 96 packed159 = true := by
  apply row
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact step1590_96
  · exact step1591_96
  · exact step1592_96
  · exact step1593_96
  · exact step1594_96
  · exact step1595_96
  · exact step1596_96
  · exact step1597_96
  · exact step1598_96
  · exact step1599_96
theorem row97 : checkRow 159 97 packed159 = true := by decide +kernel
theorem step1590_98 : Branch 1590 3 98 := by unfold Branch; decide +kernel
theorem step1591_98 : Branch 1591 3 98 := by unfold Branch; decide +kernel
theorem step1592_98 : Branch 1592 3 98 := by unfold Branch; decide +kernel
theorem step1593_98 : Branch 1593 3 98 := by unfold Branch; decide +kernel
theorem step1594_98 : Branch 1594 3 98 := by unfold Branch; decide +kernel
theorem step1595_98 : Branch 1595 3 98 := by unfold Branch; decide +kernel
theorem step1596_98 : Branch 1596 3 98 := by unfold Branch; decide +kernel
theorem step1597_98 : Branch 1597 3 98 := by unfold Branch; decide +kernel
theorem step1598_98 : Branch 1598 3 98 := by unfold Branch; decide +kernel
theorem step15990_98 : Branch 15990 2 98 := by unfold Branch; decide +kernel
theorem step15991_98 : Branch 15991 2 98 := by unfold Branch; decide +kernel
theorem step15992_98 : Branch 15992 2 98 := by unfold Branch; decide +kernel
theorem step15993_98 : Branch 15993 2 98 := by unfold Branch; decide +kernel
theorem step15994_98 : Branch 15994 2 98 := by unfold Branch; decide +kernel
theorem step15995_98 : Branch 15995 2 98 := by unfold Branch; decide +kernel
theorem step15996_98 : Branch 15996 2 98 := by unfold Branch; decide +kernel
theorem step15997_98 : Branch 15997 2 98 := by unfold Branch; decide +kernel
theorem step15998_98 : Branch 15998 2 98 := by unfold Branch; decide +kernel
theorem step15999_98 : Branch 15999 2 98 := by unfold Branch; decide +kernel
theorem step1599_98 : Branch 1599 3 98 := by
  apply join
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact step15990_98
  · exact step15991_98
  · exact step15992_98
  · exact step15993_98
  · exact step15994_98
  · exact step15995_98
  · exact step15996_98
  · exact step15997_98
  · exact step15998_98
  · exact step15999_98
theorem row98 : checkRow 159 98 packed159 = true := by
  apply row
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact step1590_98
  · exact step1591_98
  · exact step1592_98
  · exact step1593_98
  · exact step1594_98
  · exact step1595_98
  · exact step1596_98
  · exact step1597_98
  · exact step1598_98
  · exact step1599_98
theorem row99 : checkRow 159 99 packed159 = true := by decide +kernel
theorem dec9 : decade 9 := by
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row90
  · exact row91
  · exact row92
  · exact row93
  · exact row94
  · exact row95
  · exact row96
  · exact row97
  · exact row98
  · exact row99
#print axioms dec9

end RecordPacking.Quarter.Last
