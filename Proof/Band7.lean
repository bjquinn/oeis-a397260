import MatrixLate
import Matrix7
import End88
import End96
import End98
namespace RecordPacking.Matrix
open Simd Short Finset
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem line6799 : Line 7 747 6799 3 := by
  apply line_ok (L:=[]) (by decide) (by decide) (by decide)
  · decide +kernel
  intro s hs
  simp at hs

theorem line6899 : Line 7 747 6899 3 := by
  apply line_ok (L:=[]) (by decide) (by decide) (by decide)
  · decide +kernel
  intro s hs
  simp at hs

theorem late6999_88 : Per 7 747 6999 3 88 :=
  per_ok last88 safe88 (by decide +kernel)

theorem late6999_96 : Per 7 747 6999 3 96 :=
  per_ok last96 safe96 (by decide +kernel)

theorem late6999_98 : Per 7 747 6999 3 98 :=
  per_ok last98 safe98 (by decide +kernel)

theorem line6999 : Line 7 747 6999 3 := by
  apply line_ok (L:=[88,96,98]) (by decide) (by decide) (by decide)
  · decide +kernel
  intro s hs
  simp at hs
  rcases hs with rfl|rfl|rfl
  · exact late6999_88
  · exact late6999_96
  · exact late6999_98

theorem band7 : Band 7 747 12 := by
  apply row_ok (by decide) row7
  intro u hu hd
  have := mem_Ico.mp hu
  simp [deferred] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> first | omega | exact line6799 | exact line6899 | exact line6999

#print axioms band7
end RecordPacking.Matrix