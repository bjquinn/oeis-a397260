import NextJ
import NextK

import NextL
import NextM
import NextN
import NextO
import NextP
import NextQ
import NextR
import NextS
import NextT
import NextU
import NextV
import Record28
import Challengers
namespace RecordPacking.Quarter.Next
open OMA.S_oeis_a397260

set_option maxHeartbeats 4000000 in
theorem cases120 (p : ℕ) (hl : 100 ≤ p) (hu : p < 120) : Passed p := by
  have h : p=100 ∨ p=101 ∨ p=102 ∨ p=103 ∨ p=104 ∨ p=105 ∨ p=106 ∨ p=107 ∨ p=108 ∨ p=109 ∨ p=110 ∨ p=111 ∨ p=112 ∨ p=113 ∨ p=114 ∨ p=115 ∨ p=116 ∨ p=117 ∨ p=118 ∨ p=119 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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



set_option maxHeartbeats 4000000 in
theorem cases140 (p : ℕ) (hl : 120 ≤ p) (hu : p < 140) : Passed p := by
  have h : p=120 ∨ p=121 ∨ p=122 ∨ p=123 ∨ p=124 ∨ p=125 ∨ p=126 ∨ p=127 ∨ p=128 ∨ p=129 ∨ p=130 ∨ p=131 ∨ p=132 ∨ p=133 ∨ p=134 ∨ p=135 ∨ p=136 ∨ p=137 ∨ p=138 ∨ p=139 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact run135
  · exact run136
  · exact run137
  · exact run138
  · exact run139



set_option maxHeartbeats 4000000 in
theorem cases150 (p : ℕ) (hl : 140 ≤ p) (hu : p < 150) : Passed p := by
  have h : p=140 ∨ p=141 ∨ p=142 ∨ p=143 ∨ p=144 ∨ p=145 ∨ p=146 ∨ p=147 ∨ p=148 ∨ p=149 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact run140
  · exact run141
  · exact run142
  · exact run143
  · exact run144
  · exact run145
  · exact run146
  · exact run147
  · exact run148
  · exact run149



set_option maxHeartbeats 4000000 in
theorem cases160 (p : ℕ) (hl : 150 ≤ p) (hu : p < 160) : Passed p := by
  have h : p=150 ∨ p=151 ∨ p=152 ∨ p=153 ∨ p=154 ∨ p=155 ∨ p=156 ∨ p=157 ∨ p=158 ∨ p=159 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact run150
  · exact run151
  · exact run152
  · exact run153
  · exact run154
  · exact run155
  · exact run156
  · exact run157
  · exact run158
  · exact run159


theorem all_large {m : ℕ} (lo : 5999988 ≤ m) (hi : m<15999996) :
    A m < threshold m := by
  by_cases u : m < 10000000
  · exact through10 lo u
  apply verified lo hi rfl
  by_cases a : m/100000<120
  · exact cases120 _ (by omega) a
  by_cases b : m/100000<140
  · exact cases140 _ (by omega) b
  by_cases d : m/100000<150
  · exact cases150 _ (by omega) d
  exact cases160 _ (by omega) (by omega)

theorem record29 : IsRecord 15999996 := by
  refine ⟨by decide,?_⟩
  intro m hm h
  apply lt_of_lt_of_le _ (lower_sixteen 5)
  by_cases u : m<5999988
  · exact (below25 hm u).trans_le (by decide)
  have v := all_large (le_of_not_gt u) h
  apply v.trans_le
  unfold threshold
  split_ifs <;> decide

theorem scale_six : IsRecord 5999988 ∧ IsRecord 7999998 ∧ IsRecord 9999996 ∧
    IsRecord 9999998 ∧ IsRecord 15999996 :=
  ⟨record25,record26,record27,record28,record29⟩

#print axioms record29
#print axioms scale_six
end RecordPacking.Quarter.Next

namespace RecordPacking.Short.Fixed.Frontier.Link
open Finset OMA.S_oeis_a397260

def SevenOn : Prop :=
  ∀ k ∈ Icc 7 14, ∀ m ∈ Ico (cutoff k) (16*10^k-4),
    ¬Verified k m (needed k m) → A m < needed k m * 9^(k-2)

theorem restore_six (h : SevenOn) : Challengers := by
  intro k hk m hm no
  obtain ⟨l,u⟩ := mem_Icc.mp hk
  by_cases e : k=6
  · subst k
    have lo : 3800000 ≤ m := (mem_Ico.mp hm).1
    have hi : m<15999996 := (mem_Ico.mp hm).2
    by_cases v : m<5999988
    · rw [needed,if_pos (show m<6*10^6-12 from v)]
      exact Quarter.below25 (by omega) v
    rw [needed,if_neg (show ¬m<6*10^6-12 from v)]
    exact Quarter.Next.all_large (le_of_not_gt v) hi
  exact h k (mem_Icc.mpr ⟨by omega,u⟩) m hm no

theorem after_six (scores : SevenOn) (rows : OpenRows) (payments : FortyNine) : Target :=
  final_step (restore_six scores) rows payments

#print axioms restore_six
#print axioms after_six
end RecordPacking.Short.Fixed.Frontier.Link
