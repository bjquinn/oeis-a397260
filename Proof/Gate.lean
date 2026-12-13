import Deep
import Record35
namespace RecordPacking.Deep
open Finset OMA.S_oeis_a397260 Short Short.Fixed.Frontier Short.Fixed.Frontier.Link
open Thin Pratt
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def mask : List ℕ → ℕ
  | [] => 0
  | r::rs => ((1:ℕ) <<< r) ||| mask rs

theorem inside {s : ℕ} {rs : List ℕ} (h : (mask rs).testBit s=true) : s ∈ rs := by
  induction rs with
  | nil => simp [mask] at h
  | cons r rs ih =>
    rw [mask,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at h
      have e : s=r := by simpa [eq_comm] using h
      simp [e]
    exact List.mem_cons_of_mem _ (ih h)

noncomputable def test (c z p d r : ℕ) : Prop :=
  (c=9 ∧ p=899999 ∧ z=1 ∧ d=1 ∧ r%100=85) ∨
  (r%100 ∈ allowed ∧
    (fine c p d 0 r < Matrix.enough c (standard c) z 0 ∨
     fine c p d 1 r < Matrix.enough c (standard c) z 1))

noncomputable instance testDec (c z p d r : ℕ) : Decidable (test c z p d r) := by
  unfold test
  infer_instance

theorem rescue : Matrix.read (marks 9 899999 2 1 1) 85 = 0 := by decide +kernel

theorem test_ok {c z p d m l : ℕ} (hc : c ∈ Ico 2 17) (hm : 200000000≤m)
    (hi : m<c*10^(z+8+l)) (hp : p=m/10^(l+3+d))
    (hs : (p+1)*10^d≤16000000000000) (hd : d≤6) (ht : test c z p d (m%1000)) :
    A m<standard c*9^(z+6+l) := by
  rcases ht with ⟨rfl,rfl,rfl,rfl,h⟩|⟨a,u|u⟩
  · have x : m%100=85 := by omega
    rw [show l+3+1=l+2+2 by omega] at hp
    exact through_two hc hm hi hp (by decide) (by decide) (by decide : 1≤2)
      (by rw [x]; exact rescue)
  · exact fine_bound_deep hc hm hi hp hs hd (by decide : 0≤2) (by rwa [show m%100=m%1000%100 by omega]) u
  · exact fine_bound_deep hc hm hi hp hs hd (by decide : 1≤2) (by rwa [show m%100=m%1000%100 by omega]) u

def Tree (c z : ℕ) (x : ℕ × ℕ) : Prop :=
  ∀ l m : ℕ, 1≤z+l → z+l≤6 → 200000000≤m → (c-1)*10^(z+8+l)≤m →
    m<c*10^(z+8+l) → m<16*10^(z+8+l)-4 →
    x.1=m/10^(l+3) → x.2.testBit (m%1000)=true →
    A m < needed (z+8+l) m * 9^(z+6+l)

def Forest (c z : ℕ) (xs : Lookup) := ∀ x ∈ xs, Tree c z x

theorem nil (c z : ℕ) : Forest c z [] := by simp [Forest]

theorem add {c z : ℕ} {x : ℕ × ℕ} {xs : Lookup} (a : Tree c z x)
    (b : Forest c z xs) : Forest c z (x::xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl|h
  · exact a
  exact b _ h

noncomputable def verify (c z p v : ℕ) (rs : List ℕ) (xs : Lookup) (cert : List Chain) : Prop :=
  c ∈ Ico 2 17 ∧ (p+1)*10≤16000000000000 ∧
  (z=0 ∨ batch (z+8) p cert=v) ∧
  (z=6 ∨ (mask rs=v ∧ ∀ r ∈ rs, test c (z+1) p 1 r ∨
    ∀ i ∈ range 10, (bits (p*10+i) xs).testBit r=true ∨ test c (z+1) (p*10+i) 0 r))

noncomputable instance verifyDec (c z p v : ℕ) (rs : List ℕ) (xs : Lookup) (cert : List Chain) :
    Decidable (verify c z p v rs xs cert) := by
  unfold verify
  infer_instance

#print axioms rescue
#print axioms test_ok
end RecordPacking.Deep
