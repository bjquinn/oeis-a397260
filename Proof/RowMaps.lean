import Projection

/-!
# Four-digit spacing certificates from short decimal tables
-/
namespace RecordPacking
open Finset OMA.S_oeis_a397260

def SeparatedBy (g : ℕ) (s : Finset ℕ) :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → i+g ≤ j

def RowBound (n g M : ℕ) :=
  ∀ s : Finset ℕ, (∀ i ∈ s, i < 10^n) → SeparatedBy g s →
    (∑ i ∈ s, chunk n i) ≤ M

theorem realize_bound {n g M : ℕ} (hg : 0 < g) (cert : RowBound n g M) :
    ∃ f : ℕ → ℕ, f (10^n) ≤ M ∧ ∀ i < 10^n,
      f i ≤ f (i+1) ∧ f (i+1-g) + chunk n i ≤ f (i+1) := by
  classical
  let sets := fun t => (range t).powerset.filter (SeparatedBy g)
  let value := fun s : Finset ℕ => ∑ i ∈ s, chunk n i
  let f := fun t => (sets t).sup value
  have mem {s : Finset ℕ} {t : ℕ} :
      s ∈ sets t ↔ (∀ i ∈ s, i < t) ∧ SeparatedBy g s := by
    simp only [sets, mem_filter, mem_powerset, subset_iff, mem_range]
  have opt (t : ℕ) : ∃ s ∈ sets t, f t = value s := by
    have ne : (sets t).Nonempty := ⟨∅,mem.mpr (by simp [SeparatedBy])⟩
    exact exists_mem_eq_sup _ ne _
  refine ⟨f,?_,?_⟩
  · obtain ⟨s,hs,eq⟩ := opt (10^n)
    rw [eq]
    exact cert s (mem.mp hs).1 (mem.mp hs).2
  intro t _
  constructor
  · obtain ⟨s,hs,eq⟩ := opt t
    rw [eq]
    exact le_sup (f:=value) (mem.mpr ⟨fun i hi => (mem.mp hs).1 i hi |>.trans
      (Nat.lt_succ_self t), (mem.mp hs).2⟩ : s ∈ sets (t+1))
  · obtain ⟨s,hs,eq⟩ := opt (t+1-g)
    obtain ⟨lt,sep⟩ := mem.mp hs
    have h : t ∉ s := by
      intro ht
      have := lt t ht
      omega
    have good : insert t s ∈ sets (t+1) := by
      apply mem.mpr
      constructor
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · omega
        · have := lt i hi; omega
      intro i hi j hj hij
      rcases mem_insert.mp hi with rfl | his
      · rcases mem_insert.mp hj with rfl | hjs
        · omega
        · have := lt j hjs; omega
      rcases mem_insert.mp hj with rfl | hjs
      · have := lt i his; omega
      exact sep i his j hjs hij
    rw [eq,add_comm, ← show value (insert t s)=chunk n t + value s by
      unfold value; rw [sum_insert h]]
    exact le_sup (f:=value) good

/-- Discard a final digit, paying at most nine and changing the gap by ten. -/
theorem attach_low {n g M : ℕ} (hg : 0 < g) (cert : RowBound n g M) :
    RowBound (n+1) (10*g) (9*M) := by
  intro s small sep
  have hsep {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) (lt : i < j) :
      i/10 + g ≤ j/10 := by
    have := sep i hi j hj lt
    omega
  have inj : Set.InjOn (fun i => i/10) ↑s := by
    intro i hi j hj h
    change i/10=j/10 at h
    rcases lt_trichotomy i j with b|b|b
    · have := hsep hi hj b; omega
    · exact b
    · have := hsep hj hi b; omega
  have hb : (∑ z ∈ s.image (fun i => i/10),chunk n z) ≤ M := by
    apply cert
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10),←pow_succ]
      exact small i hi
    intro u hu v hv h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact hsep hi hj (by omega)
  rw [sum_image inj] at hb
  refine le_trans ?_ (Nat.mul_le_mul_left 9 hb)
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [chunk,mul_comm]
  exact Nat.mul_le_mul_right _ (by omega)

theorem chunk_high (n i : ℕ) :
    chunk (n+1) i = (i/10^n%10) * chunk n i := by
  induction n generalizing i with
  | zero => simp [chunk]
  | succ n ih =>
    change chunk (n+1) (i/10) * (i%10) = _
    rw [ih, Nat.div_div_eq_div_mul, ← pow_succ', mul_assoc]
    rfl

/-- Partition by the first digit. No spacing across different parts is needed. -/
theorem attach_high {n g M : ℕ} (cert : RowBound n g M) :
    RowBound (n+1) g (45*M) := by
  intro s small sep
  have ht : 0 < 10^n := by positivity
  have hmap : ∀ i ∈ s, i/10^n ∈ range 10 := by
    intro i hi
    rw [mem_range,Nat.div_lt_iff_lt_mul ht,← pow_succ']
    exact small _ hi
  rw [← sum_fiberwise_of_maps_to hmap (chunk (n+1)),
      ← show (∑ a ∈ range 10, a)=45 by decide,sum_mul]
  apply sum_le_sum
  intro a ha
  let t := s.filter (fun i => i/10^n=a)
  have eq (i : ℕ) (hi : i ∈ t) : i % 10^n + a*10^n = i := by
    rw [← (mem_filter.mp hi).2,add_comm,Nat.div_add_mod']
  have inj : Set.InjOn (fun i => i%10^n) ↑t := by
    intro i hi j hj h
    exact (eq i hi).symm.trans ((congrArg (fun z => z + a*10^n) h).trans (eq j hj))
  have hb : (∑ r ∈ t.image (fun i => i%10^n), chunk n r) ≤ M := by
    apply cert _ (fun i h => by
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact Nat.mod_lt _ ht)
    intro u hu v hv h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    have h1 := eq i hi
    have h2 := eq j hj
    have := sep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 (by omega)
    omega
  rw [sum_image inj] at hb
  refine le_trans ?_ (Nat.mul_le_mul_left a hb)
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [chunk_high, (mem_filter.mp hi).2, Nat.mod_eq_of_lt (mem_range.mp ha),chunk_mod]

end RecordPacking
