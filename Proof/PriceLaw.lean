import EvalRows
import UniformTail
namespace RecordPacking.EvalRows
open Finset OMA.S_oeis_a397260

theorem digit_ok (s y : ℕ) : digit s y = chunk s y := by
  induction s generalizing y with
  | zero => rfl
  | succ k ih => rw [digit,chunk,ih]

theorem pair_ok {a : ℕ} (ha : a ∈ Ico 10 100) : digit 2 a = digProd a := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp ha
  have h := digProd_append (show 0 < a/10 by omega) (Nat.mod_lt a (by decide : 0 < 10))
  rw [Nat.div_add_mod',single_dp (a/10) (mem_Ico.mpr ⟨by omega,by omega⟩)] at h
  rw [h,digit,digit,digit,one_mul,Nat.mod_eq_of_lt (show a/10 < 10 by omega),mul_comm]

theorem peak {i n : ℕ} (f : ℕ → ℕ) (hi : i < n) : f i ≤ highest f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [highest]
    by_cases h : i=n
    · subst i; exact le_max_right _ _
    exact le_trans (ih (by omega)) (le_max_left _ _)

theorem entry_vec {f : ℕ → ℕ} {i : ℕ} (hi : i < 100) : entry (vec f) i = f i := by
  unfold entry vec
  rw [Array.getElem?_ofFn,dif_pos hi]
  rfl

theorem low (r q y : ℕ) (hy : y < 100) (eq : q*y%100=r%100) :
    chunk 2 y ≤ entry (weights r) (q%100) := by
  unfold weights
  rw [entry_vec (Nat.mod_lt _ (by decide))]
  apply le_trans _ (peak _ hy)
  rw [Nat.mod_mul_mod,if_pos eq,digit_ok]

theorem built_size (g i : ℕ) (w : Array ℕ) : (build g w i).size = i+1 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [build,Array.size_push,ih]

theorem prior {g i n : ℕ} (w : Array ℕ) (h : i ≤ n) :
    line (build g w n) i = line (build g w i) i := by
  induction n with
  | zero =>
    have : i=0 := by omega
    subst i
    rfl
  | succ n ih =>
    by_cases hi : i=n+1
    · rw [hi]
    rw [build]
    refine Eq.trans ?_ (ih (by omega))
    unfold line
    rw [Array.getElem?_push,built_size,if_neg hi]

def cell (g : ℕ) (w : Array ℕ) (n h : ℕ) := entry (line (build g w n) n) h

theorem grow (g i q : ℕ) (w : Array ℕ) (hg : 0 < g) :
    cell g w (i+1) (q%100) =
      max (cell g w i (q%100)) (cell g w (i+1-g) ((q+1)%100) + chunk 4 i * entry w (q%100)) := by
  have h : line (build g w (i+1)) (i+1) =
      update (line (build g w i) i) (line (build g w i) (i+1-g)) w i := by
    rw [build]
    unfold line
    rw [Array.getElem?_push,built_size,if_pos rfl]
    rfl
  unfold cell
  rw [h,prior (g:=g) (i:=i+1-g) w (by omega : i+1-g ≤ i)]
  unfold update
  dsimp only
  rw [entry_vec (Nat.mod_lt _ (by decide)),digit_ok,show (q%100+1)%100=(q+1)%100 by omega]

theorem sub_ok (w : Array ℕ) (n : ℕ) (hn : n ≤ 90) :
    subtotal w n = ∑ a ∈ Ico 10 (10+n), digProd a * best w a := by
  induction n with
  | zero => simp [subtotal]
  | succ n ih =>
    rw [subtotal,← Nat.add_assoc 10 n 1,sum_Ico_succ_top (by omega : 10 ≤ 10+n),
      ih (by omega),pair_ok (mem_Ico.mpr ⟨by omega,by omega⟩)]

theorem sound (r R : ℕ) (h : price r ≤ R) :
    Paired.JointRow r 10 R (Ico 10 100) := by
  let w := weights r
  refine ⟨fun a => a*a/10,best w,entry w,fun a => cell (a*a/10) w,?_,low r,?_,?_,?_⟩
  · intro a ha
    have a10 := (mem_Ico.mp ha).1
    exact ⟨by omega,Nat.div_pos (by have := Nat.mul_le_mul a10 a10; omega) (by decide),
      Nat.div_mul_le_self _ _⟩
  · intro a ha i _ q
    have a10 := (mem_Ico.mp ha).1
    have ok : 0 < a*a/10 := Nat.div_pos (by have := Nat.mul_le_mul a10 a10; omega) (by decide)
    dsimp only
    rw [grow _ i q w ok]
    exact ⟨le_max_left _ _,le_max_right _ _⟩
  · intro a _ q
    exact peak _ (Nat.mod_lt q (by decide : 0<100))
  · exact (sub_ok w 90 (by decide)).symm.le.trans h

def Checks : Prop :=
  price 78 ≤ 3490000000 ∧ price 98 ≤ 3490000000 ∧ price 88 ≤ 4910000000

theorem three (h : Checks) : Paired.ThreeRows :=
  ⟨sound _ _ h.1,sound _ _ h.2.1,sound _ _ h.2.2⟩

#print axioms three
end RecordPacking.EvalRows
