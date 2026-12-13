import MatrixRow
namespace RecordPacking.Matrix
open Finset
def deferred (p : ℕ) : Bool :=
  p=11999 ∨ p=6799 ∨ p=6899 ∨ p=6999
def coarse (c T p a : ℕ) : Prop :=
  test c T p a ∨ ∀ i ∈ range 10, deferred (p*10+i) = true ∨ test c T (p*10+i) (a+1)
noncomputable instance coarseDec (c T p a : ℕ) : Decidable (coarse c T p a) := by
  unfold coarse
  infer_instance
#print axioms coarse
end RecordPacking.Matrix