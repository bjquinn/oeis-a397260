import ElevenGrid
namespace RecordPacking.Eleven
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000

theorem ten2 : ∀ j ∈ Finset.range 10, slot (20+j) = true := by decide +kernel

#print axioms ten2
end RecordPacking.Eleven
