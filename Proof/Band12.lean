import MatrixLate
import Matrix12
import End56
import End76
import End88
import End92
import End96
namespace RecordPacking.Matrix
open Simd Short Finset
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem late11999_56 : Per 12 1017 11999 3 56 :=
  per_ok last56 safe56 (by decide +kernel)

theorem late11999_76 : Per 12 1017 11999 3 76 :=
  per_ok last76 safe76 (by decide +kernel)

theorem late11999_88 : Per 12 1017 11999 3 88 :=
  per_ok last88 safe88 (by decide +kernel)

theorem late11999_92 : Per 12 1017 11999 3 92 :=
  per_ok last92 safe92 (by decide +kernel)

theorem late11999_96 : Per 12 1017 11999 3 96 :=
  per_ok last96 safe96 (by decide +kernel)

theorem line11999 : Line 12 1017 11999 3 := by
  apply line_ok (L:=[56,76,88,92,96]) (by decide) (by decide) (by decide)
  · decide +kernel
  intro s hs
  simp at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact late11999_56
  · exact late11999_76
  · exact late11999_88
  · exact late11999_92
  · exact late11999_96

theorem band12 : Band 12 1017 12 := by
  apply row_ok (by decide) row12
  intro u hu hd
  have := mem_Ico.mp hu
  simp [deferred] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> first | omega | exact line11999

#print axioms band12
end RecordPacking.Matrix