import MatrixTop
import Band14
import Band15
namespace RecordPacking.Short.Fixed.Frontier.Link
open Finset OMA.S_oeis_a397260 RecordPacking.Matrix

def FiveRows : Prop := ∀ c ∈ [6,8,9,10,16], Row c

theorem five_left (scores : EightOn) (rows : FiveRows) : Target := by
  apply seven_left scores
  intro c hc
  by_cases h : c ∈ [6,8,9,10,16]
  · exact rows c h
  simp at hc h
  have u : c=14 ∨ c=15 := by omega
  rcases u with rfl|rfl
  · exact of_band band14 (by decide) (by decide)
  · exact of_band band15 (by decide) (by decide)

#print axioms five_left
end RecordPacking.Short.Fixed.Frontier.Link