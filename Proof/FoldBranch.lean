import FoldCoverage
namespace RecordPacking.Matrix
open Finset Short Short.Fixed.Frontier OMA.S_oeis_a397260

theorem tree {c p a : ℕ} (hc : c ∈ Ico 2 17)
    (ha : a<6) (pos : 0<p) (hs : p<1600000) (L : List ℕ)
    (pass : ∀ i ∈ range 10, (p*10+i) ∈ L ∨ simple (p*10+i) (a+1) c = true)
    (later : ∀ u ∈ L, Clear c u (a+1)) : Clear c p a := by
  apply ten_clear ha
  intro i hi
  rcases pass i hi with y|y
  · exact later _ y
  have := mem_range.mp hi
  exact quick_clear hc (by omega) (by omega) (by omega) y

theorem full_row {c : ℕ} (h : Clear c (c-1) 0) : Link.Row c := by
  intro m l hm lo hi out
  have pos : 0 < 10^(15+l) := by positivity
  have a := (Nat.le_div_iff_mul_le pos).mpr lo
  have b := (Nat.div_lt_iff_lt_mul pos).mpr hi
  exact h _ _ hm hi (by rw [Nat.sub_zero]; omega) out

#print axioms tree
#print axioms full_row
end RecordPacking.Matrix