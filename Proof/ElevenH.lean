import ElevenGrid
namespace RecordPacking.Eleven
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000

theorem ten7 : ∀ j ∈ Finset.range 10, slot (70+j) = true := by decide +kernel

#print axioms ten7
end RecordPacking.Eleven
