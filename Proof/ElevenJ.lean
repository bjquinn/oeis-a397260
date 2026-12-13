import ElevenGrid
namespace RecordPacking.Eleven
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000

theorem ten9 : ∀ j ∈ Finset.range 10, slot (90+j) = true := by decide +kernel

#print axioms ten9
end RecordPacking.Eleven
