import ElevenGrid
namespace RecordPacking.Eleven
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000

theorem ten3 : ∀ j ∈ Finset.range 10, slot (30+j) = true := by decide +kernel

#print axioms ten3
end RecordPacking.Eleven
