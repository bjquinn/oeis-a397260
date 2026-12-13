import LongBlocks
namespace RecordPacking.Strips
open Finset OMA.S_oeis_a397260

def coeff (z m : ℕ) := z / place m % base

theorem place_step (n : ℕ) : place (n+1) = base * place n := by
  rw [place_eq, pow_succ', place_eq]

theorem series_lt (f : ℕ → ℕ) (n : ℕ) (hb : ∀ i < n, f i < base) :
    (∑ i ∈ range n, f i * place i) < place n := by
  induction n with
  | zero => simp [place_eq]
  | succ n ih =>
    rw [sum_range_succ,place_step]
    have a := ih (fun i hi => hb i (by omega))
    have b := Nat.mul_le_mul_right (place n) (show f n+1 ≤ base from hb n (by omega))
    rw [add_mul,one_mul] at b
    omega

theorem at_pos (f : ℕ → ℕ) (n m : ℕ) (hb : ∀ i < n, f i < base) (hm : m < n) :
    coeff (∑ i ∈ range n, f i * place i) m = f m := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ]
    have hs := place_pos m
    have h := fun i (hi : i < n) => hb i (by omega)
    by_cases e : m=n
    · subst n
      rw [coeff, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt (series_lt f m h), zero_add,
        Nat.mod_eq_of_lt (hb _ (by omega))]
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ n by omega)
    have hp : f n * place n = (f n * place k * base) * place m := by
      have ex : place n = place (m+1) * place k := by rw [← place_add,← hk]
      rw [ex,place_step]; ring
    rw [hp, coeff,Nat.add_mul_div_right _ _ hs,Nat.add_mul_mod_self_right]
    exact ih h (by omega)

theorem units (n : ℕ) : repunit n = ∑ i ∈ range n, place i := by
  have eq : (∑ i ∈ range n, place i)*(base-1)+1 = place n := by
    induction n with
    | zero => simp [place_eq]
    | succ n ih =>
      have b : place n * (base-1) + place n = base*place n := by
        rw [← Nat.mul_succ, show (base-1).succ=base by decide,Nat.mul_comm]
      rw [sum_range_succ,add_mul,place_step]
      omega
  rw [repunit,← eq,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by decide : 0 < base-1)]

theorem mask_eq (k n N : ℕ) (h : n ≤ N) :
    k * repunit n = ∑ i ∈ range N, (if i<n then k else 0)*place i := by
  rw [units,mul_sum]
  have he : (range N).filter (fun i => i<n) = range n := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  simp only [ite_mul,zero_mul]
  rw [← sum_filter,he]


def term (L i : ℕ) := if i=0 then 0 else A (L+i)

theorem expanded {L : ℕ} (hl : L+W ≤ 1600000) :
    value L = ∑ i ∈ range (W+1), term L i * place i := by
  have step (n : ℕ) : (∑ i ∈ Ico 1 (n+1), A (L+i) * place i) =
      ∑ i ∈ range (n+1), term L i * place i := by
    rw [← Nat.Ico_zero_eq_range, ← sum_Ico_consecutive (fun i => term L i * place i)
      (by decide : 0 ≤ (1:ℕ)) (by omega : 1 ≤ n+1)]
    have e : (∑ i ∈ Ico 0 1, term L i * place i) = 0 := by simp [term]
    rw [e,zero_add]
    apply sum_congr rfl
    intro i hi
    have := (mem_Ico.mp hi).1
    rw [term,if_neg (by omega)]
  exact (value_eq hl).trans (step W)

theorem small {L : ℕ} (hl : L+W ≤ 1600000) (i : ℕ) (hi : i < W+1) :
    term L i < base/2 := by
  unfold term
  split
  · decide
  next h =>
    have g := global_bound (n:=L+i) (k:=7) (by omega) (by omega)
    unfold base
    omega

theorem rejected {x : ℕ} (hx : x < base) (hz : x &&& (base/2)=0) : x < base/2 := by
  change x &&& 2^25 = 0 at hz
  have y := congrArg (fun z => z / 2^25) hz
  change (x &&& 2^25) / 2^25 = 0 / 2^25 at y
  rw [Nat.and_div_two_pow,Nat.div_self (by decide : 0 < (2:ℕ)^25),Nat.zero_div] at y
  unfold base at *
  by_contra! h
  rw [show x/2^25=1 by omega] at y
  exact absurd y (by decide)

theorem read_and {x y m : ℕ} (he : x &&& y = 0) :
    coeff x m &&& coeff y m = 0 := by
  have r := congrArg (fun z => coeff z m) he
  dsimp only [coeff] at r
  have ep : place m = 2^(26*m) := by rw [place,Nat.shiftLeft_eq,one_mul]
  rw [ep,Nat.and_div_two_pow] at r
  unfold base at r
  rw [Nat.and_mod_two_pow,← ep,Nat.zero_div,Nat.zero_mod] at r
  exact r


theorem from_test {L n t : ℕ} (hl : L+W ≤ 1600000) (ht : t ≤ base/2)
    (ok : test (value L) n t = true) :
    (0 < n → n ≤ W → A (L+n)=t) ∧
      ∀ m : ℕ, 0 < m → m ≤ W → m < n → A (L+m) < t := by
  have ha := small hl
  constructor
  · intro hn hu
    have hit : coeff (value L) n = t := (of_decide_eq_true ok).1 hu
    rw [expanded hl,at_pos (term L) _ _ (fun i h => (ha i h).trans_le (by unfold base; omega))
      (by omega),term, if_neg (by omega : n ≠ 0)] at hit
    exact hit
  intro m hm hu hn
  let y := min n (W+1)
  let f (i : ℕ) := if i<y then base/2 else 0
  let g (i : ℕ) := term L i + (if i<y then base/2-t else 0)
  have hf (i : ℕ) (_ : i < W+1) : f i < base := by unfold f; split <;> decide
  have hg (i : ℕ) (hi : i < W+1) : g i < base := by
    have h := ha i hi
    unfold g; split <;> omega
  have e : ((value L + (base/2-t)*repunit y) &&& (base/2*repunit y)) = 0 := (of_decide_eq_true ok).2
  have cut : y ≤ W+1 := min_le_right _ _
  rw [expanded hl,mask_eq _ _ _ cut,mask_eq _ _ _ cut,← sum_add_distrib] at e
  simp only [← add_mul] at e
  have r := read_and (m:=m) e
  change (coeff (∑ i ∈ range (W+1), g i * place i) m &&&
      coeff (∑ i ∈ range (W+1), f i * place i) m) = 0 at r
  rw [at_pos g _ _ hg (by omega), at_pos f _ _ hf (by omega)] at r
  have v := hg m (by omega)
  have hlt : m < y := by unfold y; omega
  have hfm : f m = base/2 := if_pos hlt
  rw [hfm] at r
  have z := rejected v r
  unfold g at z
  rw [if_pos hlt,term,if_neg (by omega : m≠0)] at z
  omega

theorem locate {i : ℕ} (hp : 0 < i) (hu : i ≤ 1600000) :
    ∃ j < 200, j*W < i ∧ i ≤ j*W+W := by
  refine ⟨(i-1)/W,?_⟩
  unfold W
  omega

theorem checked_at {j n t : ℕ} (hj : j<200) (hn : j*W < n) (ht : t ≤ base/2)
    (h : (n,t) ∈ targets) :
    (0 < n-j*W → n-j*W ≤ W → A (j*W+(n-j*W))=t) ∧
      ∀ m : ℕ, 0 < m → m ≤ W → m < n-j*W → A (j*W+m) < t := by
  have cert := List.all_eq_true.mp (all_blocks j hj) (n,t) h
  apply from_test (by unfold W; omega) ht
  change (decide (n ≤ j*W) || test (value (j*W)) (n-j*W) t) = true at cert
  rw [decide_eq_false (Nat.not_le_of_lt hn),Bool.false_or] at cert
  exact cert

theorem early {n : ℕ} (mem : n ∈ targets.map Prod.fst) : IsRecord n := by
  have ok : ∀ a ∈ targets, 0 < a.1 ∧ a.1 ≤ 1600000 ∧ a.2 ≤ base/2 := by decide +kernel
  obtain ⟨⟨b,t⟩,h,rfl⟩ := List.mem_map.mp mem
  have hb : 0 < b ∧ b ≤ 1600000 ∧ t ≤ base/2 := ok (b,t) h
  obtain ⟨j,hj,lo,hi⟩ := locate hb.1 hb.2.1
  have ht := (checked_at hj lo hb.2.2 h).1 (by omega) (by omega)
  rw [Nat.add_sub_of_le lo.le] at ht
  refine ⟨hb.1,?_⟩
  intro m hm hmb
  obtain ⟨k,hk,l,u⟩ := locate hm (hmb.le.trans hb.2.1)
  have r := (checked_at hk (l.trans hmb) hb.2.2 h).2 (m-k*W) (by omega) (by omega) (by omega)
  rw [Nat.add_sub_of_le l.le] at r
  exact r.trans_eq ht.symm

theorem first_scales :
    (∀ k : ℕ, k < 6 → IsRecord (8*10^k-2)) ∧
    (∀ k : ℕ, k < 6 → IsRecord (16*10^k-4)) ∧
    (∀ k : ℕ, 1 ≤ k → k < 7 → IsRecord (10^k-4)) ∧
    (∀ k : ℕ, 1 ≤ k → k < 6 → IsRecord (6*10^k-12)) ∧
    (∀ k : ℕ, 5 ≤ k → k < 7 → IsRecord (10^k-2)) := by
  have h : (∀ k ∈ range 6, 8*10^k-2 ∈ targets.map Prod.fst) ∧
      (∀ k ∈ range 6, 16*10^k-4 ∈ targets.map Prod.fst) ∧
      (∀ k ∈ Ico 1 7, 10^k-4 ∈ targets.map Prod.fst) ∧
      (∀ k ∈ Ico 1 6, 6*10^k-12 ∈ targets.map Prod.fst) ∧
      (∀ k ∈ Ico 5 7, 10^k-2 ∈ targets.map Prod.fst) := by decide +kernel
  exact ⟨fun k hk => early (h.1 k (mem_range.mpr hk)),
    fun k hk => early (h.2.1 k (mem_range.mpr hk)),
    fun k lo hi => early (h.2.2.1 k (mem_Ico.mpr ⟨lo,hi⟩)),
    fun k lo hi => early (h.2.2.2.1 k (mem_Ico.mpr ⟨lo,hi⟩)),
    fun k lo hi => early (h.2.2.2.2 k (mem_Ico.mpr ⟨lo,hi⟩))⟩

#print axioms first_scales
end RecordPacking.Strips
