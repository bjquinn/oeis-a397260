import Ord10x12
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem tight10_9999999 : Clear 10 9999999 6 :=
  narrow_clear (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem tight10_999999 : Clear 10 999999 5 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9999995,9999996,9999997,9999998,9999999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact tight10_9999995
  · exact tight10_9999996
  · exact tight10_9999997
  · exact tight10_9999998
  · exact tight10_9999999

theorem tight10_99999 : Clear 10 99999 4 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [999995,999996,999997,999998,999999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact tight10_999995
  · exact tight10_999996
  · exact tight10_999997
  · exact tight10_999998
  · exact tight10_999999

theorem tight10_9999 : Clear 10 9999 3 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [99995,99996,99997,99998,99999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact tight10_99995
  · exact tight10_99996
  · exact tight10_99997
  · exact tight10_99998
  · exact tight10_99999

theorem tight10_999 : Clear 10 999 2 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [9993,9995,9996,9997,9998,9999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact tight10_9993
  · exact tight10_9995
  · exact tight10_9996
  · exact tight10_9997
  · exact tight10_9998
  · exact tight10_9999

theorem tight10_99 : Clear 10 99 1 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [991,993,994,995,996,997,998,999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tight10_991
  · exact tight10_993
  · exact tight10_994
  · exact tight10_995
  · exact tight10_996
  · exact tight10_997
  · exact tight10_998
  · exact tight10_999

theorem tight10_9 : Clear 10 9 0 := by
  apply tree (by decide) (by decide) (by decide) (by decide) [90,91,92,93,94,95,96,97,98,99] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tight10_90
  · exact tight10_91
  · exact tight10_92
  · exact tight10_93
  · exact tight10_94
  · exact tight10_95
  · exact tight10_96
  · exact tight10_97
  · exact tight10_98
  · exact tight10_99

theorem ordinary10 : Link.Row 10 := full_row tight10_9
#print axioms ordinary10
end RecordPacking.Matrix
