import SimdLong
import SimdLimit
namespace RecordPacking.Simd
open OMA.S_oeis_a397260

theorem d_step (t j : ℕ) (u : ℕ → ℕ) (ht : t<10^14) (hj : j<14)
    (pos : ∀ i < 1000, 0<u i) (sm : ∀ i < 1000, u i ≤ 20000000) :
    digit (10^j * vec 1000 u) (vec 1000 (fun i => digProd (head t (u i) (j+1))))
      (vec 1000 (fun i => remain t (u i) (j+1))) =
    (vec 1000 (fun i => remain t (u i) j),vec 1000 (fun i => raw (head t (u i) j))) := by
  have pp (i : ℕ) (hi : i<1000) : 0<10^j*u i := Nat.mul_pos (by positivity) (pos i hi)
  have ss (i : ℕ) (hi : i<1000) : 10*(10^j*u i) < H := by
    have a := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : (0:ℕ)<10) hj.le) (sm i hi)
    exact (Nat.mul_le_mul_left 10 a).trans_lt (by decide)
  have dp (i : ℕ) (_hi : i<1000) : 10 * digProd (head t (u i) (j+1)) < H := by
    have a := Short.simple_bound (head t (u i) (j+1))
    have b : head t (u i) (j+1) ≤ t := Nat.div_le_self _ _
    unfold H
    omega
  have rr (i : ℕ) (hi : i<1000) : remain t (u i) (j+1) < 10*(10^j*u i) := by
    rw [remain,pow_succ',mul_assoc]
    exact Nat.mod_lt _ (Nat.mul_pos (by decide) (pp i hi))
  rw [vec_mul,digit_eq _ _ _ pp ss dp rr]
  apply congrArg₂ Prod.mk
  · apply vec_congr
    intro i hi
    rw [remain,remain,pow_succ',mul_assoc,Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)]
  · apply vec_congr
    intro i hi
    rw [next_head,raw,remain,pow_succ',mul_assoc,mul_comm 10,Nat.mod_mul_right_div_self]
    rfl

theorem gate {t q n : ℕ} (hq : 0<q) (hn : 0<n) :
    t/n+1 ≤ q ↔ t/q<n := by
  rw [← Nat.lt_iff_add_one_le,Nat.div_lt_iff_lt_mul hn,Nat.div_lt_iff_lt_mul hq,mul_comm]

theorem ones_eq : ones = vec 1000 (fun _ => 1) := by simpa using constant 1

theorem high (t j : ℕ) (u : ℕ → ℕ) (ht : t<10^14) (hj : j<14)
    (pos : ∀ i < 1000, 0<u i) (sm : ∀ i < 1000, u i ≤ 20000000)
    (n : ℕ) (hn : 0<n) :
    ones &&& ge (10^j * vec 1000 u) ((t/n+1)*ones) =
      vec 1000 (fun i => if head t (u i) j < n then 1 else 0) := by
  have ss (i : ℕ) (hi : i<1000) : 10^j*u i < H :=
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : (0:ℕ)<10) hj.le) (sm i hi)).trans_lt (by decide)
  have sz : t/n+1 < H := by have := Nat.div_le_self t n; unfold H; omega
  rw [← take,constant,ones_eq,vec_mul,take_eq _ _ _ ss (fun _ _ => sz) (fun _ _ => by decide)]
  apply vec_congr
  intro i hi
  have h := gate (t:=t) (Nat.mul_pos (by positivity : 0<10^j) (pos i hi)) hn
  unfold head
  split_ifs <;> first | rfl | tauto

theorem prev_vec (t j : ℕ) (u : ℕ → ℕ) (ht : t<10^14) (hj : j<14)
    (pos : ∀ i < 1000, 0<u i) (sm : ∀ i < 1000, u i ≤ 20000000) :
    let p := vec 1000 (fun i => digProd (head t (u i) (j+1)))
    let v := vec 1000 (fun i => raw (head t (u i) j))
    v - (p &&& ge v p) + (ones &&& ge (10^j * vec 1000 u) ((t/2+1)*ones)) =
    vec 1000 (fun i => prior (head t (u i) j)) := by
  have sp (i : ℕ) (_hi : i<1000) : digProd (head t (u i) (j+1)) < H := by
    have a := Short.simple_bound (head t (u i) (j+1))
    have b : head t (u i) (j+1) ≤ t := Nat.div_le_self _ _
    unfold H
    omega
  have sv (i : ℕ) (_hi : i<1000) : raw (head t (u i) j) < H := by
    have a := Short.simple_bound (head t (u i) j)
    have b : head t (u i) j ≤ t := Nat.div_le_self _ _
    have c := next_dp (head t (u i) j)
    unfold H
    omega
  dsimp only
  rw [← take,take_eq _ _ _ sv sp sp,high _ _ _ ht hj pos sm 2 (by decide),
    vec_sub _ _ (by intro i hi; split <;> omega),vec_add]
  apply vec_congr
  intro i hi
  rw [next_head,prior]

#print axioms d_step
#print axioms prev_vec
end RecordPacking.Simd
