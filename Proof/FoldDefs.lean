import MatrixRow
namespace RecordPacking.Matrix
open Simd Finset
def portions (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => portions x k + ((x >>> (8800*k)) % ((1:ℕ) <<< 8800))
def folded (x : ℕ) :=
  Strips.total (fun i => if i < 100 then read (portions x 10) i * table i else 0) 0 7
def signal (x t : ℕ) := (folded x + cap (H-t)) &&& cap H
#print axioms signal
end RecordPacking.Matrix