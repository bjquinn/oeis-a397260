import DoubleGrid

namespace RecordPacking.Clip
open Finset Strips Grid
def guardBit : ℕ := 2^25
def block (f : ℕ → ℕ) := ∑ i ∈ range 100, f i * place i
def Checked (f : ℕ → ℕ) := ∀ i < 100, f i < base

def clip (x t : ℕ) :=
  let y := x + (guardBit-t)*repunit 100
  let flags := (y &&& (guardBit*repunit 100))/guardBit
  y &&& ((guardBit-1)*flags)

theorem read (x y m : ℕ) : coeff (x &&& y) m = coeff x m &&& coeff y m := by
  dsimp only [coeff]
  have ep : place m = 2^(26*m) := by rw [place,Nat.shiftLeft_eq,one_mul]
  rw [ep,Nat.and_div_two_pow]
  unfold base
  rw [Nat.and_mod_two_pow]

theorem block_and {f g : ℕ → ℕ} (hf : Checked f) (hg : Checked g) :
    block f &&& block g = block (fun i => f i &&& g i) := by
  let z := block f &&& block g
  have hz : z < place 100 := Nat.lt_of_le_of_lt Nat.and_le_left (series_lt f 100 hf)
  have u := unfold_num z 100
  rw [Nat.div_eq_of_lt hz,zero_mul,add_zero] at u
  refine u.symm.trans ?_
  apply sum_congr rfl
  intro i hi
  dsimp only [z]
  rw [read]
  unfold block
  rw [at_pos f _ _ hf (mem_range.mp hi), at_pos g _ _ hg (mem_range.mp hi)]

theorem flag {x : ℕ} (hx : x < base) :
    x &&& guardBit = guardBit * (x/guardBit) := by
  have l : (x &&& 2^25) % 2^25 = 0 := by
    rw [Nat.and_mod_two_pow,Nat.mod_self,Nat.and_zero]
  have u := Nat.mod_add_div (x &&& 2^25) (2^25)
  rw [l,zero_add,Nat.and_div_two_pow,Nat.div_self (by decide : 0<(2:ℕ)^25)] at u
  unfold guardBit
  unfold base at hx
  have alt : x/2^25=0 ∨ x/2^25=1 := by omega
  rcases alt with a|a <;> rw [a] at u ⊢ <;> exact u.symm

theorem clip_one {x t : ℕ} (hx : x < guardBit) (ht : t ≤ guardBit) :
    let y := x+(guardBit-t)
    y &&& ((guardBit-1)*(y/guardBit)) = x-t := by
  dsimp only
  unfold guardBit at *
  by_cases h : x<t
  · rw [show (x+(2^25-t))/2^25 = 0 by omega,mul_zero,Nat.and_zero]
    omega
  rw [show (x+(2^25-t))/2^25 = 1 by omega,mul_one,Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem clip_eq {f : ℕ → ℕ} {t : ℕ} (hf : ∀ i < 100, f i < guardBit) (ht : t ≤ guardBit) :
    clip (block f) t = block (fun i => f i - t) := by
  let g := fun i => f i + (guardBit-t)
  have hg : Checked g := by
    intro i hi
    have e := hf i hi
    unfold g guardBit base at *
    omega
  have y : block f + (guardBit-t)*repunit 100 = block g := by
    unfold block g
    rw [units,mul_sum,← sum_add_distrib]
    simp only [add_mul]
  have z : guardBit*repunit 100 = block (fun _ => guardBit) := by
    rw [units,mul_sum]
    rfl
  have e : block g &&& block (fun _ => guardBit) = guardBit * block (fun i => g i / guardBit) := by
    rw [block_and hg (fun _ _ => by decide)]
    unfold block
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    dsimp only
    rw [flag (hg i (mem_range.mp hi)),mul_assoc]
  let m := fun i => (guardBit-1)*(g i / guardBit)
  have hm : Checked m := by
    intro i hi
    have b := hg i hi
    unfold m guardBit base at *
    omega
  have mk : (guardBit-1)*block (fun i => g i / guardBit) = block m := by
    unfold m block
    rw [mul_sum]
    simp only [mul_assoc]
  dsimp only [clip]
  rw [y,z,e,Nat.mul_div_cancel_left _ (by decide : 0<guardBit),mk,block_and hg hm]
  unfold block
  apply sum_congr rfl
  intro i hi
  exact congrArg (fun x => x * place i) (clip_one (hf i (mem_range.mp hi)) ht)

#print axioms clip_eq
end RecordPacking.Clip
