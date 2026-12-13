import MatrixStage
import End64
import End88
import End96
namespace RecordPacking.Matrix
open Simd Short Finset
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem late14399_64 : Per 15 1017 14399 3 64 :=
  per_ok last64 safe64 (by decide +kernel)

theorem late14399_88 : Per 15 1017 14399 3 88 :=
  per_ok last88 safe88 (by decide +kernel)

theorem line14399 : Line 15 1017 14399 3 := by
  apply line_ok (L:=[64,88]) (by decide) (by decide) (by decide)
  · decide +kernel
  intro s hs
  simp at hs
  rcases hs with rfl|rfl
  · exact late14399_64
  · exact late14399_88

theorem line14699 : Line 15 1017 14699 3 := by
  apply line_ok (L:=[]) (by decide) (by decide) (by decide)
  · decide +kernel
  intro s hs
  simp at hs

theorem late14799_96 : Per 15 1017 14799 3 96 :=
  per_ok last96 safe96 (by decide +kernel)

theorem line14799 : Line 15 1017 14799 3 := by
  apply line_ok (L:=[96]) (by decide) (by decide) (by decide)
  · decide +kernel
  intro s hs
  simp at hs
  rcases hs with rfl
  · exact late14799_96

theorem line14959 : Line 15 1017 14959 3 := by
  apply line_ok (L:=[]) (by decide) (by decide) (by decide)
  · decide +kernel
  intro s hs
  simp at hs

theorem line14996 : Line 15 1017 14996 3 := by
  apply line_ok (L:=[]) (by decide) (by decide) (by decide)
  · decide +kernel
  intro s hs
  simp at hs

theorem late14998_88 : Per 15 1017 14998 3 88 :=
  per_ok last88 safe88 (by decide +kernel)

theorem line14998 : Line 15 1017 14998 3 := by
  apply line_ok (L:=[88]) (by decide) (by decide) (by decide)
  · decide +kernel
  intro s hs
  simp at hs
  rcases hs with rfl
  · exact late14998_88

theorem line149990 : Line 15 1017 149990 4 :=
  simple_line (by decide) (by decide) (by decide) (by decide +kernel)

theorem line149991 : Line 15 1017 149991 4 :=
  simple_line (by decide) (by decide) (by decide) (by decide +kernel)

theorem line149992 : Line 15 1017 149992 4 :=
  simple_line (by decide) (by decide) (by decide) (by decide +kernel)

theorem line149993 : Line 15 1017 149993 4 :=
  simple_line (by decide) (by decide) (by decide) (by decide +kernel)

theorem line149994 : Line 15 1017 149994 4 :=
  simple_line (by decide) (by decide) (by decide) (by decide +kernel)

theorem line149995 : Line 15 1017 149995 4 :=
  simple_line (by decide) (by decide) (by decide) (by decide +kernel)

theorem line149996 : Line 15 1017 149996 4 :=
  simple_line (by decide) (by decide) (by decide) (by decide +kernel)

theorem line149997 : Line 15 1017 149997 4 :=
  simple_line (by decide) (by decide) (by decide) (by decide +kernel)

theorem line149998 : Line 15 1017 149998 4 :=
  simple_line (by decide) (by decide) (by decide) (by decide +kernel)

theorem late149999_88 : Per 15 1017 149999 4 88 :=
  per_ok last88 safe88 (by decide +kernel)

theorem line149999 : Line 15 1017 149999 4 := by
  apply line_ok (L:=[88]) (by decide) (by decide) (by decide)
  · decide +kernel
  intro s hs
  simp at hs
  rcases hs with rfl
  · exact late149999_88

theorem child14999 : ∀ i ∈ range 10, Line 15 1017 (14999*10+i) 4 := by
  intro i hi
  have := mem_range.mp hi
  have z : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact line149990
  · exact line149991
  · exact line149992
  · exact line149993
  · exact line149994
  · exact line149995
  · exact line149996
  · exact line149997
  · exact line149998
  · exact line149999

#print axioms child14999
end RecordPacking.Matrix