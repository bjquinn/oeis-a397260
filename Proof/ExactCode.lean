import PrattChain
import ThinScan
namespace RecordPacking.Pratt
open Finset OMA.S_oeis_a397260 Short.Fixed.Frontier.Link
set_option maxHeartbeats 3200000

def badge (k p : ℕ) (x : Chain) : ℕ :=
  if (x.value/1000=p ∧ (16*10^k-4≤x.value ∨
      (x.valid=true ∧ x.charge < needed k x.value * 9^(k-2))))
  then (1:ℕ) <<< (x.value%1000) else 0

def batch (k p : ℕ) : List Chain → ℕ
  | [] => 0
  | h::t => badge k p h ||| batch k p t

def Checked (k : ℕ) (x : ℕ × ℕ) :=
  ∀ m : ℕ, m/1000=x.1 → x.2.testBit (m%1000)=true → m<16*10^k-4 →
    A m < needed k m * 9^(k-2)

theorem checked {k p v : ℕ} (xs : List Chain) (h : batch k p xs = v) :
    Checked k (p,v) := by
  subst v
  intro m hp good hi
  change m/1000=p at hp
  change (batch k p xs).testBit (m%1000)=true at good
  induction xs with
  | nil => simp [batch] at good
  | cons a l ih =>
    rw [batch,Nat.testBit_or,Bool.or_eq_true] at good
    rcases good with x|x
    · rw [badge] at x
      split at x
      next h =>
        rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at x
        have y : a.value%1000=m%1000 := by simpa [eq_comm] using x
        have hm : m=a.value := by have := h.1; omega
        subst m
        exact (a.charge_ok (h.2.resolve_left (by omega)).1).trans_lt
          (h.2.resolve_left (by omega)).2
      next => simp at x
    exact ih x

def Complete (k : ℕ) (xs : Thin.Lookup) : Prop :=
  ∀ x ∈ xs, Checked k x

theorem empty (k : ℕ) : Complete k [] := by simp [Complete]

theorem push {k : ℕ} {x : ℕ × ℕ} {xs : Thin.Lookup} (a : Checked k x)
    (b : Complete k xs) : Complete k (x::xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl|h
  · exact a
  exact b _ h

theorem solve {m k p : ℕ} {xs : Thin.Lookup} (all : Complete k xs)
    (hp : p=m/1000) (bad : (Thin.bits p xs).testBit (m%1000)=true)
    (hi : m<16*10^k-4) : A m < needed k m*9^(k-2) := by
  obtain ⟨v,h,g⟩ := Thin.has_bits bad
  exact all _ h m hp.symm g hi

#print axioms solve
#print axioms checked
end RecordPacking.Pratt