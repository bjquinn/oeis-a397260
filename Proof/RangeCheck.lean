import RangeCore
namespace RecordPacking.Short
open Finset

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pass10 : checkPrefix 582 2 10 1 2 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pass11 : checkPrefix 582 2 11 1 2 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pass12 : checkPrefix 582 2 12 1 2 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pass13 : checkPrefix 582 2 13 1 2 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pass14 : checkPrefix 582 2 14 1 2 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pass15 : checkPrefix 582 2 15 1 2 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pass16 : checkPrefix 582 2 16 1 2 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pass17 : checkPrefix 582 2 17 1 2 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pass18 : checkPrefix 582 2 18 1 2 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pass19 : checkPrefix 582 2 19 1 2 = true := by decide +kernel

theorem band2 (p : ℕ) (hp : p ∈ Ico 10 20) : checkPrefix 582 2 p 1 2 = true := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp hp
  have z : p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 ∨ p = 19 := by omega
  rcases z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pass10
  · exact pass11
  · exact pass12
  · exact pass13
  · exact pass14
  · exact pass15
  · exact pass16
  · exact pass17
  · exact pass18
  · exact pass19
#print axioms band2
end RecordPacking.Short
