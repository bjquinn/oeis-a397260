import ExtendGrid
namespace RecordPacking.Extend
open Finset Strips Grid

def FullPass (p : ℕ) := ∃ x z : ℕ,
    81*Grid.bound p < base ∧ Grid.big vec p = x ∧
    (∀ r ∈ Finset.range 100, coeff z r = 0 → coeff x r < 19251614) ∧
    ∀ r ∈ Finset.range 100, flag p z r = true

end RecordPacking.Extend
