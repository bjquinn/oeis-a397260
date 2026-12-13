import Switch
import Tree6x4
import Tree7x0
import Tree8x8
import Tree9x4
import Tree10x44
import Tree12x0
import Tree14x1
import Tree15x0
import Tree16x37
namespace RecordPacking.Deep
open Finset Short.Fixed.Frontier.Link

theorem all_ranges (c : ℕ) (hc : c ∈ Icc 4 16) : Range c := by
  have h : c=4 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8 ∨ c=9 ∨ c=10 ∨ c=11 ∨ c=12 ∨ c=13 ∨ c=14 ∨ c=15 ∨ c=16 := by
    obtain ⟨a,b⟩ := mem_Icc.mp hc
    omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact range4
  · exact range5
  · exact range6
  · exact range7
  · exact range8
  · exact range9
  · exact range10
  · exact range11
  · exact range12
  · exact range13
  · exact range14
  · exact range15
  · exact range16

theorem every_record : Target := combination all_ranges

end RecordPacking.Deep

namespace OMA.S_oeis_a397260
theorem verified_all :
    (∀ k : ℕ, IsRecord (8 * 10 ^ k - 2)) ∧
    (∀ k : ℕ, IsRecord (16 * 10 ^ k - 4)) ∧
    (∀ k : ℕ, 1 ≤ k → IsRecord (10 ^ k - 4)) ∧
    (∀ k : ℕ, 1 ≤ k → IsRecord (6 * 10 ^ k - 12)) ∧
    (∀ k : ℕ, 4 < k → IsRecord (10 ^ k - 2)) :=
  RecordPacking.Deep.every_record
end OMA.S_oeis_a397260

#print axioms OMA.S_oeis_a397260.verified_all
