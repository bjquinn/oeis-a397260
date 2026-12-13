import SmallChecks
import Envelope
namespace RecordPacking.Grid
open Finset Short OMA.S_oeis_a397260

theorem short_mass : (∑ d ∈ Ico 1 3800, digProd d) ≤ 585270 := by
  have join (a b : ℕ) (h : 1 ≤ a) (hh : a ≤ b) :
      (∑ d ∈ Ico 1 a, digProd d) + (∑ d ∈ Ico a b, digProd d) =
      ∑ d ∈ Ico 1 b, digProd d := sum_Ico_consecutive digProd h hh
  have s : (∑ d ∈ Ico 1 1000, digProd d) = 93195 := Inner.mass_all 3
  have m1 : (∑ d ∈ Ico 1000 2000, digProd d) = 91125 := by
    have a := mass 1 3 (by decide)
    rw [show digProd 1=1 by decide] at a
    exact a
  have m2 : (∑ d ∈ Ico 2000 3000, digProd d) = 182250 := by
    have a := mass 2 3 (by decide)
    rw [show digProd 2=2 by decide] at a
    exact a
  have m3 : (∑ d ∈ Ico 3000 4000, digProd d) = 273375 := by
    have a := mass 3 3 (by decide)
    rw [show digProd 3=3 by decide] at a
    exact a
  have last : (∑ d ∈ Ico 3900 4000, digProd d) = 54675 := by
    have a := mass 39 2 (by decide)
    rw [show digProd 39=27 by decide] at a
    exact a
  have a := join 1000 2000 (by decide) (by decide)
  have b := join 2000 3000 (by decide) (by decide)
  have c := join 3000 4000 (by decide) (by decide)
  have d := join 3900 4000 (by decide) (by decide)
  have e := join 3800 3900 (by decide) (by decide)
  omega

theorem six {m : ℕ} (hm : 0 < m) (hu : m < 3800000) : A m < 582*9^4 := by
  by_cases h : m < 2000000
  · exact double_range (t:=0) hm h
  let p := m/100000
  have hp : p ∈ Ico 20 38 := mem_Ico.mpr (by unfold p; omega)
  have pos : 0 < p := by unfold p; omega
  have lo : p*10^(0+5) ≤ m := Nat.div_mul_le_self m 100000
  have hi : m < (p+1)*10^(0+5) := by unfold p; omega
  have b : worth vec p (m%100) < 3200000 :=
    read_check (by omega) (fun a ha => (table a (mem_range.mpr ha)).1)
      (fun a ha i hi => (table a (mem_range.mpr ha)).2.1 i (mem_range.mpr hi)) (early_checks p hp)
  have head : (∑ q ∈ Ico 1 1000, via m q) ≤ worth vec p (m%100) * 9^0 := by
    rw [worth,sum_mul]
    refine le_trans (sum_le_sum (fun _ hq => term_le (l:=0) hq pos lo hi)) ?_
    exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (le_refl _) (by decide))
      (fun _ _ _ => Nat.zero_le _)
  have tail : (∑ d ∈ m.divisors.filter (fun d => d*1000 ≤ m), digProd d) ≤ 585270 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)) short_mass
    intro d hd
    obtain ⟨hd,l⟩ := mem_filter.mp hd
    exact mem_Ico.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hm,by omega⟩
  have z := cofactor_sum (Q:=1000) hm
  rw [pow_zero,mul_one] at head
  omega

theorem seven {m l : ℕ} (hm : 0 < m) (hu : m < 359*10^(l+5)) :
    A m < 582*9^(l+5) := by
  by_cases lo : m < 300*10^(l+5)
  · apply three_range hm
    rwa [show 3*10^(l+7)=300*10^(l+5) by ring]
  have pos : 0 < (10:ℕ)^(l+5) := by positivity
  have lower := (Nat.le_div_iff_mul_le pos).mpr (le_of_not_gt lo)
  have upper := (Nat.div_lt_iff_lt_mul pos).mpr hu
  let i := m/10^(l+5)-300
  have hi : i < 59 := by unfold i; omega
  have eq : (4-1)*100+i=m/10^(l+5) := by unfold i; omega
  refine intervals (c:=4) (i:=i) (l:=l) (by decide) (by omega) (span i (mem_range.mpr hi)) ?_ ?_
  · rw [eq]; exact Nat.div_mul_le_self _ _
  · rw [eq,← Nat.div_lt_iff_lt_mul pos]; omega

#print axioms short_mass
#print axioms six
#print axioms seven
end RecordPacking.Grid
