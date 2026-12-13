import RibbonNumbers
import RibbonVec
namespace RecordPacking.Ribbon
open Finset

def field (r i : ℕ) := weight r / base^i % base
def cap (r : ℕ) := if r = 98 then 5300000000 else 6370000000

def band (r a : ℕ) : ℕ × ℕ :=
  if r = 98 then
    if a < 15 then (1,3450600) else
    if a < 18 then (2,1835502) else
    if a < 25 then (3,1190601) else
    if a < 35 then (6,736539) else
    if a < 46 then (12,444015) else
    if a < 53 then (21,312240) else
    if a < 65 then (28,246132) else
    if a < 75 then (42,191286) else
    if a < 89 then (56,166983) else
    (79,151875)
  else
    if a < 15 then (1,4414500) else
    if a < 18 then (2,2627775) else
    if a < 21 then (3,1613915) else
    if a < 23 then (4,1351996) else
    if a < 25 then (5,1163350) else
    if a < 27 then (6,968289) else
    if a < 34 then (7,896152) else
    if a < 35 then (11,626354) else
    if a < 37 then (12,584469) else
    if a < 38 then (13,552789) else
    if a < 46 then (14,531783) else
    if a < 47 then (21,402361) else
    if a < 49 then (22,385028) else
    if a < 52 then (24,348476) else
    if a < 57 then (27,326133) else
    if a < 59 then (32,305946) else
    if a < 61 then (34,291915) else
    if a < 65 then (37,276480) else
    if a < 72 then (42,245434) else
    if a < 75 then (51,214299) else
    if a < 82 then (56,197181) else
    if a < 87 then (67,187344) else
    (75,179820)

theorem test_if (r : ℕ) (p : Prop) [Decidable p] (x y : ℕ × ℕ)
    (hx : test r x.1 x.2 = true) (hy : test r y.1 y.2 = true) :
    test r (if p then x else y).1 (if p then x else y).2 = true := by
  by_cases h : p
  · rw [if_pos h]; exact hx
  · rw [if_neg h]; exact hy

theorem band98 (a : ℕ) : test 98 (band 98 a).1 (band 98 a).2 = true := by
  unfold band
  rw [if_pos rfl]
  refine test_if _ _ _ _ (run_98_1) ?_
  refine test_if _ _ _ _ (run_98_2) ?_
  refine test_if _ _ _ _ (run_98_3) ?_
  refine test_if _ _ _ _ (run_98_6) ?_
  refine test_if _ _ _ _ (run_98_12) ?_
  refine test_if _ _ _ _ (run_98_21) ?_
  refine test_if _ _ _ _ (run_98_28) ?_
  refine test_if _ _ _ _ (run_98_42) ?_
  refine test_if _ _ _ _ (run_98_56) ?_
  exact run_98_79

theorem band88 (a : ℕ) : test 88 (band 88 a).1 (band 88 a).2 = true := by
  unfold band
  rw [if_neg (by decide : ¬(88:ℕ) = 98)]
  refine test_if _ _ _ _ (run_88_1) ?_
  refine test_if _ _ _ _ (run_88_2) ?_
  refine test_if _ _ _ _ (run_88_3) ?_
  refine test_if _ _ _ _ (run_88_4) ?_
  refine test_if _ _ _ _ (run_88_5) ?_
  refine test_if _ _ _ _ (run_88_6) ?_
  refine test_if _ _ _ _ (run_88_7) ?_
  refine test_if _ _ _ _ (run_88_11) ?_
  refine test_if _ _ _ _ (run_88_12) ?_
  refine test_if _ _ _ _ (run_88_13) ?_
  refine test_if _ _ _ _ (run_88_14) ?_
  refine test_if _ _ _ _ (run_88_21) ?_
  refine test_if _ _ _ _ (run_88_22) ?_
  refine test_if _ _ _ _ (run_88_24) ?_
  refine test_if _ _ _ _ (run_88_27) ?_
  refine test_if _ _ _ _ (run_88_32) ?_
  refine test_if _ _ _ _ (run_88_34) ?_
  refine test_if _ _ _ _ (run_88_37) ?_
  refine test_if _ _ _ _ (run_88_42) ?_
  refine test_if _ _ _ _ (run_88_51) ?_
  refine test_if _ _ _ _ (run_88_56) ?_
  refine test_if _ _ _ _ (run_88_67) ?_
  exact run_88_75

set_option maxRecDepth 9000
set_option maxHeartbeats 4000000
def tableOK (r : ℕ) : Prop :=
  weight r = vec 20 (field r) ∧
  (∀ i ∈ range 20, field r i ≤ 81) ∧
  (∀ i ∈ range 20, ∀ y ∈ range 100, i*y%20=r%20 → chunk 2 y ≤ field r i) ∧
  (∀ a ∈ Ico 10 100, 0 < (band r a).1 ∧ 10*(band r a).1*10 ≤ a*a) ∧
  (∑ a ∈ Ico 10 100, chunk 2 a * (9*(band r a).2)) ≤ cap r

instance tableDec (r : ℕ) : Decidable (tableOK r) := by unfold tableOK; infer_instance

theorem tableChecked (r : ℕ) (hr : r=98 ∨ r=88) : tableOK r := by
  rcases hr with rfl|rfl <;> decide +kernel
#print axioms tableChecked
end RecordPacking.Ribbon
