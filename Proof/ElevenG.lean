import ElevenGrid
namespace RecordPacking.Eleven
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000

theorem ten6 : ∀ j ∈ Finset.range 10, slot (60+j) = true := by decide +kernel

#print axioms ten6
end RecordPacking.Eleven
