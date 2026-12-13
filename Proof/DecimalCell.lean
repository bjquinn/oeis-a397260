import PackedDot
import Window

namespace RecordPacking.Inner
open Finset OMA.S_oeis_a397260
open RecordPacking.Short

/-- Sum the cofactor coefficients by their residue before multiplying. -/
def bins (s : Finset ℕ) (u : ℕ → ℕ) (a : ℕ) :=
  ∑ q ∈ s.filter (fun q => q%1000=a), u q

def charge (s : Finset ℕ) (u v : ℕ → ℕ) :=
  read (2^96) 1000 (packed (2^96) 1000 (bins s u)) (rev (2^96) 1000 v)

theorem charge_eq {s : Finset ℕ} {u v : ℕ → ℕ}
    (hu : ∀ i < 1000, bins s u i ≤ 2^62) (hv : ∀ i < 1000, v i ≤ 729) :
    charge s u v = ∑ q ∈ s, u q * v (q%1000) := by
  rw [charge,read_eq _ _ (by decide) hu hv (by decide)]
  have maps : ∀ q ∈ s, q%1000 ∈ range 1000 :=
    fun q _ => mem_range.mpr (Nat.mod_lt q (by decide))
  rw [← sum_fiberwise_of_maps_to maps (fun q => u q * v (q%1000))]
  apply sum_congr rfl
  intro i _
  rw [bins,sum_mul]
  apply sum_congr rfl
  intro q hq
  exact congrArg (fun a => u q * v a) (mem_filter.mp hq).2.symm

def Fits (r : ℕ) (v : ℕ → ℕ) : Prop :=
  ∀ a < 1000, ∀ y < 1000, a*y%1000=r → chunk 3 y ≤ v a

def lead (p b q : ℕ) :=
  (Icc (p*10^b/q) (((p+1)*10^b-1)/q)).sup digProd

theorem separated {m p L b r q : ℕ} {v : ℕ → ℕ}
    (hp : p = m/10^L) (hr : r=m%1000) (hq : 0 < q)
    (hlen : b+3 ≤ L) (hy : q ≤ p*10^b) (hv : Fits r v) :
    via m q ≤ (lead p b q * 9^(L-b-3)) * v (q%1000) := by
  unfold via
  split
  next hd =>
    let d := m/q
    let t := L-b-3
    have power : 10^L=10^b*10^(3+t) := by
      rw [← pow_add, show b+(3+t)=L by unfold t; omega]
    have seg : m/10^(3+t)/10^b=p := by
      rw [hp,power,Nat.div_div_eq_div_mul,mul_comm]
    have lb : p*10^b ≤ m/10^(3+t) :=
      (Nat.le_div_iff_mul_le (by positivity)).mp seg.ge
    have ub : m/10^(3+t) ≤ (p+1)*10^b-1 := by
      have a := (Nat.div_lt_iff_lt_mul (by positivity : 0<10^b)).mp (lt_of_eq_of_lt seg (Nat.lt_succ_self p))
      exact Nat.le_sub_one_of_lt a
    have z : d/10^3/10^t = m/10^(3+t)/q := by
      unfold d
      rw [Nat.div_div_eq_div_mul, ← pow_add,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm q]
    have big : 10^3 ≤ d := by
      have a := Nat.div_pos (hy.trans lb) hq
      rw [← z] at a
      have b : 1 ≤ d/10^3 := le_trans a (Nat.div_le_self _ _)
      simpa using (Nat.le_div_iff_mul_le (by decide : 0 < (10:ℕ)^3)).mp b
    have price := digProd_suffix_bound (d/10^3) t
    rw [z] at price
    have cap : digProd (m/10^(3+t)/q) ≤ lead p b q :=
      le_sup (f := digProd) (mem_Icc.mpr ⟨Nat.div_le_div_right lb,Nat.div_le_div_right ub⟩)
    have suffix := hv (q%1000) (by omega) (d%1000) (by omega) (by
      rw [Nat.mod_mul_mod,Nat.mul_mod_mod,hr]
      unfold d
      rw [Nat.mul_div_cancel' hd])
    change digProd d ≤ _
    rw [chunk_spec 3 d big]
    exact Nat.mul_le_mul (price.trans (Nat.mul_le_mul_right _ cap)) suffix
  next => exact Nat.zero_le _

def exactCap (lo hi q r : ℕ) :=
  ((Icc ((lo-1)/q+1) (hi/q)).filter (fun d => q*d%1000=r)).sup digProd

theorem exact_ok {m lo hi q r : ℕ} (hl : 0 < lo) (hm : lo ≤ m) (hu : m ≤ hi)
    (hr : r=m%1000) (hq : 0 < q) : via m q ≤ exactCap lo hi q r := by
  unfold via
  split
  next hd =>
    apply le_sup (f:=digProd)
    rw [mem_filter,mem_Icc,Nat.mul_div_cancel' hd,hr]
    refine ⟨⟨?_,Nat.div_le_div_right hu⟩,rfl⟩
    apply Nat.succ_le_of_lt
    rw [Nat.div_lt_iff_lt_mul hq, Nat.div_mul_cancel hd]
    omega
  next => exact Nat.zero_le _

#print axioms charge_eq
#print axioms separated
#print axioms exact_ok
end RecordPacking.Inner
