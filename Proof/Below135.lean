import SevenDa
import SevenDb
import SevenDc
import SevenDd
import SevenDe
import SevenDf
import Record33
namespace RecordPacking.Quarter.Seven
open OMA.S_oeis_a397260

set_option maxHeartbeats 4000000 in
theorem cases135 (p : ℕ) (hl : 100 ≤ p) (hu : p < 135) : Passed p := by
  have h : p=100 ∨ p=101 ∨ p=102 ∨ p=103 ∨ p=104 ∨ p=105 ∨ p=106 ∨ p=107 ∨ p=108 ∨ p=109 ∨ p=110 ∨ p=111 ∨ p=112 ∨ p=113 ∨ p=114 ∨ p=115 ∨ p=116 ∨ p=117 ∨ p=118 ∨ p=119 ∨ p=120 ∨ p=121 ∨ p=122 ∨ p=123 ∨ p=124 ∨ p=125 ∨ p=126 ∨ p=127 ∨ p=128 ∨ p=129 ∨ p=130 ∨ p=131 ∨ p=132 ∨ p=133 ∨ p=134 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact run100
  · exact run101
  · exact run102
  · exact run103
  · exact run104
  · exact run105
  · exact run106
  · exact run107
  · exact run108
  · exact run109
  · exact run110
  · exact run111
  · exact run112
  · exact run113
  · exact run114
  · exact run115
  · exact run116
  · exact run117
  · exact run118
  · exact run119
  · exact run120
  · exact run121
  · exact run122
  · exact run123
  · exact run124
  · exact run125
  · exact run126
  · exact run127
  · exact run128
  · exact run129
  · exact run130
  · exact run131
  · exact run132
  · exact run133
  · exact run134

theorem through135 {m : ℕ} (lo : 35900000 ≤ m) (hi : m < 135000000) : A m < threshold m := by
  by_cases h : m < 100000000
  · exact through10 lo h
  exact verified lo (by omega) rfl (cases135 _ (by omega) (by omega))

#print axioms through135
end RecordPacking.Quarter.Seven
