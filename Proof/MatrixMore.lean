import MatrixRow
namespace RecordPacking.Matrix
open Finset
def reserved (p : ℕ) : Bool :=
  decide (p ∈ [13579,13599,13799,13959,13977,13979,13995,13997,13999,14399,14699,14799,14959,14996,14998,14999])
def staged (c T p a : ℕ) : Prop :=
  test c T p a ∨ ∀ i ∈ range 10, reserved (p*10+i) = true ∨ test c T (p*10+i) (a+1)
noncomputable instance stagedDec (c T p a : ℕ) : Decidable (staged c T p a) := by
  unfold staged
  infer_instance
#print axioms staged
end RecordPacking.Matrix