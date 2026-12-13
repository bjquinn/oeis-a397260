import MatrixTable
namespace RecordPacking.Matrix
open Finset Short

def enough (c T a j : ℕ) :=
  T * 9^(a+6) - (cap100 c * 5^(j+3) * 9^(a+5-j) + 99) / 100

noncomputable def attempt (c T p a j : ℕ) : Prop :=
  failures (gather p (B c*10^j-1)) (enough c T a j) = 0

noncomputable instance attemptDec (c T p a j : ℕ) : Decidable (attempt c T p a j) := by
  unfold attempt
  infer_instance

noncomputable def test (c T p a : ℕ) : Prop := attempt c T p a 0 ∨ attempt c T p a 1
noncomputable instance testDec (c T p a : ℕ) : Decidable (test c T p a) := by
  unfold test
  infer_instance

def two (c T p a : ℕ) : Prop :=
  test c T p a ∨ ∀ i ∈ range 10, test c T (p*10+i) (a+1)
noncomputable instance twoDec (c T p a : ℕ) : Decidable (two c T p a) := by
  unfold two
  infer_instance

#print axioms two
end RecordPacking.Matrix