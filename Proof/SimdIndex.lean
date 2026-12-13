import SimdVec
namespace RecordPacking.Simd
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

theorem index_eq : index = vec 1000 (fun i => i) := by decide +kernel
#print axioms index_eq
end RecordPacking.Simd
