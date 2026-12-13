import ElevenGrid
namespace RecordPacking.Eleven
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000

theorem ten4 : ∀ j ∈ Finset.range 10, slot (40+j) = true := by decide +kernel

#print axioms ten4
end RecordPacking.Eleven
