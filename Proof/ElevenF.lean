import ElevenGrid
namespace RecordPacking.Eleven
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000

theorem ten5 : ∀ j ∈ Finset.range 10, slot (50+j) = true := by decide +kernel

#print axioms ten5
end RecordPacking.Eleven
