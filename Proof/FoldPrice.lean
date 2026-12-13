import FoldProof
import MatrixTop
import End88
import End96
import End98
import End76
import End56
import End68
import End78
import End84
import End92
import End99
namespace RecordPacking.Matrix
open Finset Short Simd Short.Fixed.Frontier
def digits (s k : ℕ) : ℕ → ℕ :=
  (if s=88 then last88 k else (if s=96 then last96 k else (if s=98 then last98 k else (if s=76 then last76 k else (if s=56 then last56 k else (if s=68 then last68 k else (if s=78 then last78 k else (if s=84 then last84 k else (if s=92 then last92 k else (if s=99 then last99 k else (fun _ => 0)))))))))))
def codes : List ℕ := [88,96,98,76,56,68,78,84,92,99]

theorem digit_valid {s k : ℕ} (hs : s ∈ codes) (hk : k<10) :
    Simd.Safe (k*100+s) (digits s k) ∧ ∀ i<1000, digits s k i ≤ 1024 := by
  simp [codes] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simpa [digits] using safe88 k hk
  · simpa [digits] using safe96 k hk
  · simpa [digits] using safe98 k hk
  · simpa [digits] using safe76 k hk
  · simpa [digits] using safe56 k hk
  · simpa [digits] using safe68 k hk
  · simpa [digits] using safe78 k hk
  · simpa [digits] using safe84 k hk
  · simpa [digits] using safe92 k hk
  · simpa [digits] using safe99 k hk

noncomputable def packedPrice (p c j : ℕ) := gather p (B c*10^j-1)
noncomputable def signals (p a c j : ℕ) :=
  signal (packedPrice p c j) (enough c (standard c) a j)
noncomputable def simple (p a c : ℕ) : Bool :=
  if signals p a c 0 = 0 then true else decide (signals p a c 1 = 0)

noncomputable def narrow (p a c : ℕ) : Prop :=
  ∀ s ∈ range 100, read (signals p a c 2) s = 0 ∨
   (s ∈ codes ∧ ∀ k ∈ range 10,
     (a=6 ∧ (p,k*100+s) ∈ exceptional) ∨
     dot (packedPrice p c 2) (backwards (digits s k) 1000) < enough c (standard c) (a+1) 2)
noncomputable instance narrowDec (p a c : ℕ) : Decidable (narrow p a c) := by
  unfold narrow
  infer_instance

theorem signals_eq {p c j : ℕ} (hp : p<16000000) (hj : j≤2) (a : ℕ) :
    signals p a c j = failures (gather p (B c*10^j-1)) (enough c (standard c) a j) := by
  have bj : B c*10^j ≤ 200 := by
    have z : j=0 ∨ j=1 ∨ j=2 := by omega
    unfold B
    rcases z with rfl|rfl|rfl <;> split <;> decide
  obtain ⟨g,x,y,_⟩ := gather_ok hp (by omega : B c*10^j-1<200)
  rw [signals,packedPrice,signal,failures,x,folded_eq
    (fun i hi => (y i hi).trans (Nat.mul_le_mul_right _ (by omega)))]

#print axioms digit_valid
#print axioms signals_eq
end RecordPacking.Matrix