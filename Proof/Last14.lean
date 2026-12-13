import Prior14
namespace RecordPacking.Matrix
open Simd Short Finset
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem line139990 : Line 14 1017 139990 4 :=
  simple_line (by decide) (by decide) (by decide) (by decide +kernel)

theorem line139991 : Line 14 1017 139991 4 :=
  simple_line (by decide) (by decide) (by decide) (by decide +kernel)

theorem line139992 : Line 14 1017 139992 4 :=
  simple_line (by decide) (by decide) (by decide) (by decide +kernel)

theorem line139993 : Line 14 1017 139993 4 :=
  simple_line (by decide) (by decide) (by decide) (by decide +kernel)

theorem line139994 : Line 14 1017 139994 4 :=
  simple_line (by decide) (by decide) (by decide) (by decide +kernel)

theorem line139995 : Line 14 1017 139995 4 :=
  simple_line (by decide) (by decide) (by decide) (by decide +kernel)

theorem line139996 : Line 14 1017 139996 4 :=
  simple_line (by decide) (by decide) (by decide) (by decide +kernel)

theorem line139997 : Line 14 1017 139997 4 := by
  apply line_ok (L:=[]) (by decide) (by decide) (by decide)
  · decide +kernel
  intro s hs
  simp at hs

theorem line139998 : Line 14 1017 139998 4 :=
  simple_line (by decide) (by decide) (by decide) (by decide +kernel)

theorem late139999_76 : Per 14 1017 139999 4 76 :=
  per_ok last76 safe76 (by decide +kernel)

theorem late139999_96 : Per 14 1017 139999 4 96 :=
  per_ok last96 safe96 (by decide +kernel)

theorem late139999_98 : Per 14 1017 139999 4 98 :=
  per_ok last98 safe98 (by decide +kernel)

theorem line139999 : Line 14 1017 139999 4 := by
  apply line_ok (L:=[76,96,98]) (by decide) (by decide) (by decide)
  · decide +kernel
  intro s hs
  simp at hs
  rcases hs with rfl|rfl|rfl
  · exact late139999_76
  · exact late139999_96
  · exact late139999_98

theorem child13999 : ∀ i ∈ range 10, Line 14 1017 (13999*10+i) 4 := by
  intro i hi
  have := mem_range.mp hi
  have z : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact line139990
  · exact line139991
  · exact line139992
  · exact line139993
  · exact line139994
  · exact line139995
  · exact line139996
  · exact line139997
  · exact line139998
  · exact line139999

#print axioms child13999
end RecordPacking.Matrix