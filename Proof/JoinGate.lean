import Gate
namespace RecordPacking.Deep
open Finset OMA.S_oeis_a397260 Short Short.Fixed.Frontier Short.Fixed.Frontier.Link
open Thin Pratt
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

theorem node {c z p v : ℕ} (rs : List ℕ) (cert : List Chain) {xs : Lookup}
    (kids : Forest c (z+1) xs) (ok : verify c z p v rs xs cert) : Tree c z (p,v) := by
  intro l m a b hm lo hi last hp good
  change p=m/10^(l+3) at hp
  change v.testBit (m%1000)=true at good
  obtain ⟨hc,hs,t,u⟩ := ok
  cases l with
  | zero =>
    have f := Pratt.checked cert (t.resolve_left (by omega))
    have g := f m hp.symm good last
    rwa [show z+8-2=z+6 by omega] at g
  | succ l =>
    obtain ⟨hv,next⟩ := u.resolve_left (by omega)
    rw [← hv] at good
    rw [show z+8+(l+1)=z+1+8+l by omega] at lo hi last ⊢
    rw [show z+6+(l+1)=z+1+6+l by omega]
    have bound := Nat.mul_le_mul_right (9^(z+1+6+l)) (Finite.price_le lo)
    rw [show l+1+3=l+3+1 by omega] at hp
    rcases next _ (inside good) with y|y
    · exact (test_ok hc hm hi hp hs (by decide) y).trans_le bound
    let q := m/10^(l+3)
    have e : p=q/10 := by rw [hp,pow_succ,← Nat.div_div_eq_div_mul]
    have h := y (q%10) (mem_range.mpr (by omega))
    rw [show p*10+q%10=q by omega] at h
    rcases h with h|h
    · obtain ⟨w,r,s⟩ := has_bits h
      exact kids _ r l m (by omega) (by omega) hm lo hi last rfl s
    have ht : (q+1)*10^0≤16000000000000 := by rw [pow_zero,mul_one]; omega
    exact (test_ok hc hm hi (show q=m/10^(l+3+0) from rfl) ht (by decide) h).trans_le bound

def Range (c : ℕ) := ∀ k ∈ Icc 9 14, Finite.Seg k c

theorem from_forest {c : ℕ} {xs : Lookup} (hc : 3≤c)
    (orig : Region xs c (c-1) 0) (f : Forest c 0 xs) : Range c := by
  intro k hk m lo hi last
  obtain ⟨a,b⟩ := mem_Icc.mp hk
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 8≤k)
  have low : 200000000≤m := by
    have u : 10^8≤10^(8+l) := Nat.pow_le_pow_right (by decide) (by omega)
    have t := (Nat.mul_le_mul (by omega : 2≤c-1) u).trans lo
    exact t
  rw [show 8+l-2=6+l by omega]
  by_cases h : (bits (m/10^(3+l)) xs).testBit (m%1000)=true
  · obtain ⟨w,r,s⟩ := has_bits h
    exact f _ r l m (by omega) (by omega) low lo hi last (by rw [add_comm l 3]) s
  have ok := root_bound orig low lo hi (by simpa using h)
  exact ok.trans_le (Nat.mul_le_mul_right _ (Finite.price_le lo))

#print axioms node
#print axioms from_forest
end RecordPacking.Deep
