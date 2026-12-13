import Matrix15
import Last15
namespace RecordPacking.Matrix
open Finset

theorem band15 : Band 15 1017 13 := by
  apply more_ok (by decide) row15
  intro u hu hd
  have := mem_Ico.mp hu
  simp [reserved] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact Or.inl line14399
  · exact Or.inl line14699
  · exact Or.inl line14799
  · exact Or.inl line14959
  · exact Or.inl line14996
  · exact Or.inl line14998
  · exact Or.inr child14999

#print axioms band15
end RecordPacking.Matrix