import MatrixStage
import End96
import End76
import End88
import End94
import End98
namespace RecordPacking.Matrix
open Simd Short Finset
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem line13579 : Line 14 1017 13579 3 := by
  apply line_ok (L:=[]) (by decide) (by decide) (by decide)
  · decide +kernel
  intro s hs
  simp at hs

theorem late13599_96 : Per 14 1017 13599 3 96 :=
  per_ok last96 safe96 (by decide +kernel)

theorem line13599 : Line 14 1017 13599 3 := by
  apply line_ok (L:=[96]) (by decide) (by decide) (by decide)
  · decide +kernel
  intro s hs
  simp at hs
  rcases hs with rfl
  · exact late13599_96

theorem late13799_76 : Per 14 1017 13799 3 76 :=
  per_ok last76 safe76 (by decide +kernel)

theorem late13799_88 : Per 14 1017 13799 3 88 :=
  per_ok last88 safe88 (by decide +kernel)

theorem late13799_94 : Per 14 1017 13799 3 94 :=
  per_ok last94 safe94 (by decide +kernel)

theorem late13799_96 : Per 14 1017 13799 3 96 :=
  per_ok last96 safe96 (by decide +kernel)

theorem late13799_98 : Per 14 1017 13799 3 98 :=
  per_ok last98 safe98 (by decide +kernel)

theorem line13799 : Line 14 1017 13799 3 := by
  apply line_ok (L:=[76,88,94,96,98]) (by decide) (by decide) (by decide)
  · decide +kernel
  intro s hs
  simp at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact late13799_76
  · exact late13799_88
  · exact late13799_94
  · exact late13799_96
  · exact late13799_98

theorem line13959 : Line 14 1017 13959 3 := by
  apply line_ok (L:=[]) (by decide) (by decide) (by decide)
  · decide +kernel
  intro s hs
  simp at hs

theorem line13977 : Line 14 1017 13977 3 := by
  apply line_ok (L:=[]) (by decide) (by decide) (by decide)
  · decide +kernel
  intro s hs
  simp at hs

theorem late13979_96 : Per 14 1017 13979 3 96 :=
  per_ok last96 safe96 (by decide +kernel)

theorem late13979_98 : Per 14 1017 13979 3 98 :=
  per_ok last98 safe98 (by decide +kernel)

theorem line13979 : Line 14 1017 13979 3 := by
  apply line_ok (L:=[96,98]) (by decide) (by decide) (by decide)
  · decide +kernel
  intro s hs
  simp at hs
  rcases hs with rfl|rfl
  · exact late13979_96
  · exact late13979_98

theorem late13995_96 : Per 14 1017 13995 3 96 :=
  per_ok last96 safe96 (by decide +kernel)

theorem line13995 : Line 14 1017 13995 3 := by
  apply line_ok (L:=[96]) (by decide) (by decide) (by decide)
  · decide +kernel
  intro s hs
  simp at hs
  rcases hs with rfl
  · exact late13995_96

theorem late13997_76 : Per 14 1017 13997 3 76 :=
  per_ok last76 safe76 (by decide +kernel)

theorem late13997_96 : Per 14 1017 13997 3 96 :=
  per_ok last96 safe96 (by decide +kernel)

theorem late13997_98 : Per 14 1017 13997 3 98 :=
  per_ok last98 safe98 (by decide +kernel)

theorem line13997 : Line 14 1017 13997 3 := by
  apply line_ok (L:=[76,96,98]) (by decide) (by decide) (by decide)
  · decide +kernel
  intro s hs
  simp at hs
  rcases hs with rfl|rfl|rfl
  · exact late13997_76
  · exact late13997_96
  · exact late13997_98

#print axioms line13997
end RecordPacking.Matrix