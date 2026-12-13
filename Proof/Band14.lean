import Matrix14
import Last14
namespace RecordPacking.Matrix
open Finset

theorem band14 : Band 14 1017 13 := by
  apply more_ok (by decide) row14
  intro u hu hd
  have := mem_Ico.mp hu
  simp [reserved] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl line13579
  · exact Or.inl line13599
  · exact Or.inl line13799
  · exact Or.inl line13959
  · exact Or.inl line13977
  · exact Or.inl line13979
  · exact Or.inl line13995
  · exact Or.inl line13997
  · exact Or.inr child13999
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

#print axioms band14
end RecordPacking.Matrix