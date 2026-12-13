import Last135
import Last139
import Last140
import Last145
import Last149
import Last150
import Last153
import Last155
import Last156
import Last158
import LastJoin
import Below135
import ClipSound
namespace RecordPacking.Quarter.Last
open OMA.S_oeis_a397260

set_option maxHeartbeats 4000000 in
theorem cases160 (p : ℕ) (hl : 135 ≤ p) (hu : p < 160) : Passed p := by
  have h : p=135 ∨ p=136 ∨ p=137 ∨ p=138 ∨ p=139 ∨ p=140 ∨ p=141 ∨ p=142 ∨ p=143 ∨ p=144 ∨ p=145 ∨ p=146 ∨ p=147 ∨ p=148 ∨ p=149 ∨ p=150 ∨ p=151 ∨ p=152 ∨ p=153 ∨ p=154 ∨ p=155 ∨ p=156 ∨ p=157 ∨ p=158 ∨ p=159 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact run135
  · exact run136
  · exact run137
  · exact run138
  · exact run139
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

theorem through160 {m : ℕ} (lo : 35900000 ≤ m) (hi : m < 159999996) :
    A m < Seven.threshold m := by
  by_cases h : m < 135000000
  · exact Seven.through135 lo h
  exact verified (le_of_not_gt h) hi rfl (cases160 _ (by omega) (by omega))

theorem record34 : IsRecord 159999996 := by
  refine ⟨by decide,?_⟩
  intro m hm h
  apply lt_of_lt_of_le _ (lower_sixteen 6)
  by_cases u : m<35900000
  · exact (Grid.seven (l:=0) hm u).trans_le (by decide)
  have v := through160 (le_of_not_gt u) h
  apply v.trans_le
  unfold Seven.threshold
  split_ifs <;> decide

theorem scale_seven : IsRecord 59999988 ∧ IsRecord 79999998 ∧ IsRecord 99999996 ∧
    IsRecord 99999998 ∧ IsRecord 159999996 :=
  ⟨Seven.record30,Seven.record31,Seven.record32,Seven.record33,record34⟩

#print axioms record34
#print axioms scale_seven
end RecordPacking.Quarter.Last

namespace RecordPacking.Short.Fixed.Frontier.Link
open Finset OMA.S_oeis_a397260

def EightOn : Prop :=
  ∀ k ∈ Icc 8 14, ∀ m ∈ Ico (cutoff k) (16*10^k-4),
    ¬Verified k m (needed k m) → A m < needed k m * 9^(k-2)

theorem restore_seven (h : EightOn) : SevenOn := by
  intro k hk m hm no
  obtain ⟨l,u⟩ := mem_Icc.mp hk
  by_cases e : k=7
  · subst k
    have lo : 35900000 ≤ m := (mem_Ico.mp hm).1
    have hi : m < 159999996 := (mem_Ico.mp hm).2
    exact Quarter.Last.through160 lo hi
  exact h k (mem_Icc.mpr ⟨by omega,u⟩) m hm no

theorem after_seven (scores : EightOn) (rows : OpenRows) (payments : FortyNine) : Target :=
  after_six (restore_seven scores) rows payments

#print axioms restore_seven
#print axioms after_seven
end RecordPacking.Short.Fixed.Frontier.Link
