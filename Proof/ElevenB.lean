import ElevenGrid
namespace RecordPacking.Eleven
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000

theorem ten1 : ∀ j ∈ Finset.range 10, slot (10+j) = true := by decide +kernel

#print axioms ten1
end RecordPacking.Eleven
