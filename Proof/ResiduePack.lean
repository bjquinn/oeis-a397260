import Blocks
namespace RecordPacking.Paired
open Finset OMA.S_oeis_a397260

/-- An occupied position has a cofactor. Advancing the cofactor by r
moves at least g*r positions. The recurrence charges the suffix
according to the current cofactor residue. -/
theorem pack {g n q : ℕ} (hg : 0 < g) (F : ℕ → ℕ → ℕ) (w v x : ℕ → ℕ)
    (step : ∀ i < n, ∀ a : ℕ, F i (a%100) ≤ F (i+1) (a%100) ∧
      F (i+1-g) ((a+1)%100) + w i * v (a%100) ≤ F (i+1) (a%100))
    (s : Finset ℕ) (hb : ∀ a ∈ s, q ≤ a ∧ x a + g*(a-q) < n)
    (sep : ∀ a ∈ s, ∀ b ∈ s, a < b → x b + g*(b-a) ≤ x a) :
    ∑ a ∈ s, w (x a) * v (a%100) ≤ F n (q%100) := by
  induction n using Nat.strong_induction_on generalizing s q with
  | h n ih =>
    cases n with
    | zero =>
      have empty : s=∅ := eq_empty_iff_forall_notMem.mpr
        (fun a h => by have := (hb a h).2; omega)
      simp [empty]
    | succ t =>
      have down : t+1-g < t+1 := by omega
      have cut (a : ℕ) (ha : a ∈ s) (ne : a ≠ q) :
          q+1 ≤ a ∧ x a + g*(a-(q+1)) < t+1-g := by
        obtain ⟨l,u⟩ := hb a ha
        rw [show a-q=a-(q+1)+1 by omega, Nat.mul_succ] at u
        omega
      have row := step t (by omega) q
      by_cases hq : q ∈ s
      · have pos := (hb q hq).2
        by_cases eq : x q = t
        · rw [← sum_erase_add _ _ hq,eq]
          have small := ih (t+1-g) down (q:=q+1) (fun i hi => step i (by omega))
            (s.erase q) (fun a ha => cut a (mem_of_mem_erase ha) (mem_erase.mp ha).1)
            (fun a ha b hb => sep a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
          exact (Nat.add_le_add_right small _).trans row.2
        · apply le_trans _ row.1
          apply ih t (by omega) (fun i hi => step i (by omega)) s _ sep
          intro a ha
          have lo := (hb a ha).1
          refine ⟨lo,?_⟩
          rcases lo.eq_or_lt with rfl | lt
          · rw [Nat.sub_self,Nat.mul_zero,Nat.add_zero]; omega
          have := sep q hq a ha lt
          omega
      · have small := ih (t+1-g) down (q:=q+1) (fun i hi => step i (by omega))
          s (fun a ha => cut a ha (by intro eq; subst a; contradiction)) sep
        exact small.trans ((Nat.le_add_right _ _).trans row.2)


theorem cofactor_gap {m c d e a l j g q r : ℕ} (hc : 0 < c)
    (hk : m < c*10^(l+j+4)) (hd : m=d*q) (he : m=e*r) (h : d < e)
    (ha : a*10^l ≤ d) (hg : g*c ≤ a*a) :
    slot d (j+3) (l+1) + g*(q-r) ≤ slot e (j+3) (l+1) := by
  have prod : (q-r)*(d*e)=(e-d)*m := by
    rw [Nat.sub_mul,Nat.sub_mul,
      show q*(d*e)=e*m by rw [hd]; ring,
      show r*(d*e)=d*m by rw [he]; ring]
  have hs : g*(q-r)*10^(l+1) ≤ (e-d)*10^(j+3+2) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < c * 10^l)
    calc
      _ = (g*c) * ((q-r)*(10^l*10^l)*10) := by ring
      _ ≤ (a*a) * ((q-r)*(10^l*10^l)*10) := Nat.mul_le_mul_right _ hg
      _ = (q-r)*((a*10^l)*(a*10^l))*10 := by ring
      _ ≤ (q-r)*(d*e)*10 := Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul ha (ha.trans h.le)))
      _ = (e-d)*m*10 := by rw [prod]
      _ ≤ (e-d)*(c*10^(l+j+4))*10 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk.le)
      _ = _ := by ring
  unfold slot
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 10^(l+1))).mpr
  rw [Nat.add_mul]
  refine (Nat.add_le_add (Nat.div_mul_le_self _ _) hs).trans ?_
  unfold pad
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right (10^(j+3+2)) h.le
  omega
#print axioms cofactor_gap

#print axioms pack
end RecordPacking.Paired
