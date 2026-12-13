import PairLaw
import WindowFinal
namespace RecordPacking.Window
open Finset Short Strips OMA.S_oeis_a397260 Short.Fixed.Frontier
open Short.Fixed.Frontier.Link

set_option maxRecDepth 9000

theorem tail_ok {P r c : ℕ} {f : ℕ → ℕ} (r8 : r%8≠0) (r5 : r%5≠0)
    (tab : ∀ a ∈ range 1000, suffixOK a r (f a)) (s : Finset ℕ) (h : ∀ q ∈ s, q<100000) :
    Short.Fixed.Frontier.Link.row P (fun p => Short.Fixed.allowance p r c (skip p r c)) s ≤
      ∑ q ∈ s, boundTerm P f q := by
  unfold Short.Fixed.Frontier.Link.row
  apply sum_le_sum
  intro q hq
  apply Finset.sup_le
  intro p hp
  exact general_term hp (h q hq) r8 r5 tab

def upper1 (P r : ℕ) :=
  max (8*fast 13 ((P+1)*1000000-1)) (9*peak 7 (P*1000000) ((P+1)*1000000-2)) * chunk 3 r

theorem upper_first {P r c : ℕ} {f : ℕ → ℕ} (r8 : r%8≠0) (r5 : r%5≠0)
    (tab : ∀ a ∈ range 1000, suffixOK a r (f a))
    (edge : (P+1)*10^6=c*10^12)
    (near : ∀ p : ℕ, 1000-r ≤ skip p r c) (not998 : r≠998) :
    lump P r c (fun p => Short.Fixed.paired p r c (skip p r c)) ≤
    upper1 P r + boundTerm P f 2 + (1017-standard c)*9^14 := by
  unfold lump
  apply Finset.sup_le
  intro p hp
  have e : goal p r c = standard c := by rw [goal,if_neg (fun h => not998 h.2.2)]
  dsimp only
  rw [e]
  apply Nat.add_le_add_right
  have a := last_digit hp edge (near p)
  have b := general_term (q:=2) (c:=c) hp (by decide) r8 r5 tab
  unfold Short.Fixed.paired
  dsimp only
  split
  · exact (min_le_left _ _).trans (Nat.add_le_add a b)
  · exact Nat.add_le_add a b

theorem first996 :
    lump 5999999 996 6 (fun p => Short.Fixed.paired p 996 6 (skip p 996 6)) ≤
    upper1 5999999 996 + boundTerm 5999999 w996 2 + (1017-standard 6)*9^14 := by
  apply upper_first (by decide) (by decide) tab996 (by decide) _ (by decide)
  intro p
  rw [skip,if_neg (by simp)]
  decide

theorem reduce996 : upper1 5999999 996 + 686303773648830 ≤ boundTerm 5999999 w996 1 := by decide +kernel
#print axioms first996
#print axioms reduce996

theorem first999 :
    lump 9999999 999 10 (fun p => Short.Fixed.paired p 999 10 (skip p 999 10)) ≤
    upper1 9999999 999 + boundTerm 9999999 w999 2 + (1017-standard 10)*9^14 := by
  apply upper_first (by decide) (by decide) tab999 (by decide) _ (by decide)
  intro p
  rw [skip,if_neg (by simp)]
  decide

theorem reduce999 : upper1 9999999 999 + 1853020188851841 ≤ boundTerm 9999999 w999 1 := by decide +kernel
#print axioms first999
#print axioms reduce999
end RecordPacking.Window
