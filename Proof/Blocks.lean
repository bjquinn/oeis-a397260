import Records

/-!
Two-sided decimal bounds for A397260.
The cofactor q of d is determined by m=q*d. A short initial
interval for m and its final s digits constrain both ends of d.
-/

namespace RecordPacking
open Finset OMA.S_oeis_a397260

/-- Product of exactly s digits, with initial zeroes retained. -/
def chunk : ℕ → ℕ → ℕ
  | 0, _ => 1
  | s+1, y => chunk s (y/10) * (y%10)

theorem chunk_mod (s n : ℕ) : chunk s (n % 10^s) = chunk s n := by
  induction s generalizing n with
  | zero => rfl
  | succ s ih =>
    have hv : (n % 10^(s+1)) / 10 = (n/10) % 10^s := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have ht : n % 10^(s+1) % 10 = n % 10 :=
      Nat.mod_mod_of_dvd n (dvd_pow_self 10 (by omega))
    rw [chunk, chunk, hv, ht, ih]

theorem chunk_spec (s n : ℕ) (hn : 10^s ≤ n) :
    digProd n = digProd (n/10^s)*chunk s (n % 10^s) := by
  rw [chunk_mod]
  induction s generalizing n with
  | zero => simp [chunk]
  | succ s ih =>
    have hn' : 10^s ≤ n/10 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr (by rw [← pow_succ]; exact hn)
    have hp : 0 < n/10 := lt_of_lt_of_le (by positivity) hn'
    have e := digProd_append hp (Nat.mod_lt n (by decide : 0 < 10))
    rw [Nat.div_add_mod' n 10] at e
    rw [e, ih _ hn', Nat.div_div_eq_div_mul, ← pow_succ', chunk]
    ring

/-- Rigorous high interval for the quotient. The extra h+j+1 decimal places
are represented by a multiplier b. Any positive b gives a valid inequality. -/
theorem high_interval {d p b q u : ℕ} (hq : 0 < q)
    (hlo : (p*b)*10^u ≤ q*d) (hhi : q*d < ((p+1)*b)*10^u) :
    p*b/q ≤ d/10^u ∧ d/10^u ≤ ((p+1)*b-1)/q := by
  have hu : 0 < 10^u := by positivity
  constructor
  · rw [Nat.le_div_iff_mul_le hu]
    apply Nat.le_of_mul_le_mul_left _ hq
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)).trans hlo
  · rw [Nat.le_div_iff_mul_le hq, Nat.mul_comm _ q]
    have v : q*(d/10^u) < (p+1)*b := by
      apply Nat.lt_of_mul_lt_mul_right (a := 10^u)
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans_lt hhi
    omega

/-- Each admissible packed suffix and each possible high part can be
tested separately, independently of how many middle digits there are. -/
theorem end_bound {d p b q u s H W r : ℕ} (hq : 0 < q)
    (hlo : (p*b)*10^u ≤ q*d) (hhi : q*d < ((p+1)*b)*10^u)
    (hs : s ≤ u) (hd : 10^s ≤ d) (hr : q*d % 10^s = r)
    (hH : ∀ x : ℕ, p*b/q ≤ x → x ≤ ((p+1)*b-1)/q → digProd x ≤ H)
    (hW : ∀ y : ℕ, y < 10^s → q*y % 10^s = r → chunk s y ≤ W) :
    digProd d ≤ H*W*9^(u-s) := by
  have high := high_interval hq hlo hhi
  have low := hW (d % 10^s) (Nat.mod_lt _ (by positivity)) (by
    rw [Nat.mul_mod_mod,hr])
  have bound := digProd_suffix_bound (d/10^s) (u-s)
  rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le hs] at bound
  rw [chunk_spec s d hd]
  calc
    _ ≤ (H * 9^(u-s)) * W := Nat.mul_le_mul
        (bound.trans (Nat.mul_le_mul_right _ (hH _ high.1 high.2))) low
    _ = _ := by ring


/-- A four-digit suffix allows a uniform spacing floor(a^2/c).
The layer starts at 10^(l+1), the leading pair is at least a,
and the slot retains j+6 digits. -/
theorem four_gap {m c d e a l j g : ℕ} (hm : 0 < m) (hc : 0 < c)
    (hk : m < c * 10^(l+j+4)) (hd : d ∣ m) (he : e ∣ m) (h : d < e)
    (ha : a*10^l ≤ d) (hg : g*c ≤ a*a) :
    slot d (j+3) (l+1) + g ≤ slot e (j+3) (l+1) := by
  have hs : g*10^(l+1) ≤ (e-d) * 10^(j+3+2) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < c * 10^l)
    calc
      _ = (g*c) * (10^l*10^l*10) := by ring
      _ ≤ (a*a) * (10^l*10^l*10) := Nat.mul_le_mul_right _ hg
      _ = (a*10^l)*(a*10^l)*10 := by ring
      _ ≤ d*e*10 := Nat.mul_le_mul_right _ (Nat.mul_le_mul ha (ha.trans h.le))
      _ ≤ (e-d)*m*10 := Nat.mul_le_mul_right _ (divisor_space hm hd he h)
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

/-- The dynamic programming inequalities certify all separated subsets,
without a search over possible subsets. -/
theorem interval_pack {g n : ℕ} (hg : 0 < g) (f w : ℕ → ℕ)
    (step : ∀ t < n, f t ≤ f (t+1) ∧ f (t+1-g) + w t ≤ f (t+1))
    (s : Finset ℕ) (hb : ∀ i ∈ s, i < n)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i < j → i + g ≤ j) :
    ∑ i ∈ s, w i ≤ f n := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    cases n with
    | zero =>
      have : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun i h => by have := hb i h; omega)
      simp [this]
    | succ t =>
      have c := step t (by omega)
      by_cases h : t ∈ s
      · have hlt : t+1-g < t+1 := Nat.sub_lt (by omega) hg
        have sub : ∀ i ∈ s.erase t, i < t+1-g := by
          intro i hi
          obtain ⟨hne,hm⟩ := mem_erase.mp hi
          have hi' := hb i hm
          have := sep i hm t h (by omega)
          omega
        rw [← sum_erase_add _ _ h]
        exact (Nat.add_le_add_right (ih _ hlt (fun i hi => step i (by omega)) _ sub
          (fun i hi j hj => sep i (mem_of_mem_erase hi) j (mem_of_mem_erase hj))) _).trans c.2
      · apply le_trans _ c.1
        apply ih t (by omega) (fun i hi => step i (by omega)) s _ sep
        intro i hi
        have hi' := hb i hi
        exact lt_of_le_of_ne (by omega) (by intro e; subst i; contradiction)


theorem four_prefix (d l j : ℕ) :
    slot d (j+3) (l+1) / 10^4 / 10^j = d / 10^l := by
  unfold slot pad
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
    show 10^(l+1)*(10^4*10^j) = 10^(j+3+2)*10^l by ring, ← Nat.div_div_eq_div_mul]
  have hp : 0 < 10^(j+3+2) := by positivity
  rw [Nat.mul_comm d, Nat.mul_add_div hp, Nat.div_eq_of_lt (show 10^(j+3+2)-1 < 10^(j+3+2) by omega), Nat.add_zero]

/-- One prefix, including its independent four-digit packing test. -/
theorem four_fibre {s : Finset ℕ} {l j m c a u g : ℕ}
    (hm : 0 < m) (hc : 0 < c) (hk : m < c*10^(l+j+4))
    (hu : 0 < u) (hua : a*10^j ≤ u) (hg : 0 < g) (hgap : g*c ≤ a*a)
    (f : ℕ → ℕ)
    (step : ∀ t < 10^4, f t ≤ f (t+1) ∧ f (t+1-g) + chunk 4 t ≤ f (t+1))
    (hd : ∀ d ∈ s, d ∣ m) (hf : ∀ d ∈ s, slot d (j+3) (l+1) / 10^4 = u) :
    (∑ d ∈ s, digProd d)*9^(j+3+2) ≤ f (10^4)*digProd u*9^(l+1) := by
  let z := fun d => slot d (j+3) (l+1) % 10^4
  have he (d : ℕ) (h : d ∈ s) : slot d (j+3) (l+1) = u*10^4 + z d := by
    rw [← hf d h]
    exact (Nat.div_add_mod' _ _).symm
  have hsep {d e : ℕ} (h : d ∈ s) (k : e ∈ s) (hlt : d < e) : z d + g ≤ z e := by
    have ha : a*10^l ≤ d := by
      rw [← Nat.le_div_iff_mul_le (by positivity), ← four_prefix d l j, hf d h,
        Nat.le_div_iff_mul_le (by positivity)]
      exact hua
    have v := four_gap hm hc hk (hd d h) (hd e k) hlt ha hgap
    rw [he _ h, he _ k] at v
    omega
  have hinj : Set.InjOn z ↑s := by
    intro d h e k eq
    rcases lt_trichotomy d e with b|b|b
    · have := hsep h k b; omega
    · exact b
    · have := hsep k h b; omega
  have hpack : ∑ i ∈ s.image z, chunk 4 i ≤ f (10^4) := by
    apply interval_pack hg _ _ step
    · intro i h
      obtain ⟨d,_,rfl⟩ := mem_image.mp h
      exact Nat.mod_lt _ (by decide)
    · intro i hi r hr hlt
      obtain ⟨d,h,rfl⟩ := mem_image.mp hi
      obtain ⟨e,k,rfl⟩ := mem_image.mp hr
      rcases lt_trichotomy d e with b|b|b
      · exact hsep h k b
      · subst d; omega
      · have := hsep k h b; omega
  rw [sum_image hinj] at hpack
  refine le_trans ?_ (Nat.mul_le_mul_right (9^(l+1)) (Nat.mul_le_mul_right (digProd u) hpack))
  rw [sum_mul, sum_mul, sum_mul]
  refine sum_le_sum fun d h => ?_
  have big : 10^4 ≤ slot d (j+3) (l+1) := by
    rw [he d h]
    omega
  have b := digProd_suffix_bound (pad d (j+3+2)) (l+1)
  rw [pad_dp d _ (Nat.pos_of_dvd_of_pos (hd d h) hm),
    ← show slot d (j+3) (l+1) = pad d (j+3+2) / 10^(l+1) from rfl,
    chunk_spec 4 _ big, hf d h, Nat.mul_comm (digProd u)] at b
  exact b

/-- Arbitrary leading pairs, for both the full and the truncated top layer. -/
theorem four_layer {s L : Finset ℕ} {l j m c : ℕ}
    (hm : 0 < m) (hc : 0 < c) (hk : m < c*10^(l+j+4))
    (g : ℕ → ℕ) (f : ℕ → ℕ → ℕ)
    (ha : ∀ a ∈ L, 0 < a ∧ 0 < g a ∧ g a*c ≤ a*a)
    (step : ∀ a ∈ L, ∀ t < 10^4, f a t ≤ f a (t+1) ∧
       f a (t+1-g a) + chunk 4 t ≤ f a (t+1))
    (hd : ∀ d ∈ s, d ∣ m) (hs : ∀ d ∈ s, d / 10^l ∈ L) :
    (∑ d ∈ s, digProd d) * 9^(j+3+2) ≤
      (∑ a ∈ L, digProd a * f a (10^4)) * (45^j * 9^(l+1)) := by
  rw [← sum_fiberwise_of_maps_to hs digProd, sum_mul, sum_mul]
  apply sum_le_sum
  intro a h
  obtain ⟨ha', hg, hgap⟩ := ha a h
  let I := Ico (a*10^j) ((a+1)*10^j)
  let S := s.filter (fun d => d / 10^l = a)
  have hmap : ∀ d ∈ S, slot d (j+3) (l+1) / 10^4 ∈ I := by
    intro d k
    apply mem_Ico.mpr
    have := (mem_filter.mp k).2
    rw [← Nat.le_div_iff_mul_le (by positivity), ← Nat.div_lt_iff_lt_mul (by positivity),
      four_prefix]
    omega
  rw [← sum_fiberwise_of_maps_to hmap digProd, sum_mul]
  calc
    _ ≤ ∑ u ∈ I, f a (10^4) * digProd u * 9^(l+1) := by
      apply sum_le_sum
      intro u k
      have hu : 0 < u := lt_of_lt_of_le (by positivity) (mem_Ico.mp k).1
      exact four_fibre hm hc hk hu (mem_Ico.mp k).1 hg hgap (f a) (step a h)
        (fun d hd' => hd d (mem_filter.mp (mem_filter.mp hd').1).1)
        (fun d hd' => (mem_filter.mp hd').2)
    _ = _ := by
      unfold I
      rw [← sum_mul, ← mul_sum, mass _ _ ha']
      ring


/-- A certificate for one collection of decimal pairs. Its data are
independent of the exponent of the record. -/
def FourRow (c R : ℕ) (L : Finset ℕ) : Prop :=
  45*9^5 ≤ R ∧ ∃ (g : ℕ → ℕ) (f : ℕ → ℕ → ℕ),
    (∀ a ∈ L, 0 < a ∧ 0 < g a ∧ g a*c ≤ a*a) ∧
    (∀ a ∈ L, ∀ t < 10^4, f a t ≤ f a (t+1) ∧
       f a (t+1-g a) + chunk 4 t ≤ f a (t+1)) ∧
    (∑ a ∈ L, digProd a * f a (10^4)) ≤ R

theorem four_scaled {s L : Finset ℕ} {l j m c R : ℕ}
    (hm : 0 < m) (hc : 0 < c) (hk : m < c*10^(l+j+3))
    (rowOK : FourRow c R L)
    (hd : ∀ d ∈ s, d ∣ m)
    (hs : ∀ d ∈ s, d < 10^(l+1) ∧ (0 < l → d / 10^(l-1) ∈ L)) :
    9^5 * (∑ d ∈ s, digProd d) ≤ R*5^j*9^l := by
  obtain ⟨hR,g,f,ha,step,hr⟩ := rowOK
  cases l with
  | zero =>
    have sub : s ⊆ Ico 1 10 := fun d h => mem_Ico.mpr
      ⟨Nat.pos_of_dvd_of_pos (hd d h) hm, (hs d h).1⟩
    have t : ∑ d ∈ s, digProd d ≤ 45 := by
      calc
        _ ≤ ∑ d ∈ Ico 1 10, digProd d :=
          sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
        _ = ∑ d ∈ Ico 1 10, d := sum_congr rfl single_dp
        _ = 45 := by decide
    rw [pow_zero, mul_one]
    exact (Nat.mul_le_mul_left (9^5) t).trans
      (by rw [mul_comm]; exact hR.trans (Nat.le_mul_of_pos_right _ (by positivity)))
  | succ l =>
    rw [show l+1+j+3=l+j+4 by omega] at hk
    have b := four_layer hm hc hk g f ha step hd (fun d h => (hs d h).2 (by omega))
    have u := b.trans (Nat.mul_le_mul_right _ hr)
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 9^j)
    rw [show (45:ℕ)^j=5^j*9^j by rw [←mul_pow]; rfl] at u
    ring_nf at u ⊢
    exact u

theorem four_below {m c R : ℕ} (hm : 0 < m) (hc : 0 < c)
    (rowOK : FourRow c R (Ico 10 100)) (l j : ℕ)
    (hk : m < c*10^(l+j+3)) (s : Finset ℕ)
    (hd : ∀ d ∈ s, d ∣ m) (hs : ∀ d ∈ s, d < 10^(l+1)) :
    4*9^5 * (∑ d ∈ s, digProd d) ≤ 9*R*5^j*9^l := by
  have layer {l j : ℕ} (hk : m < c*10^(l+j+3)) (s : Finset ℕ)
      (hd : ∀ d ∈ s, d ∣ m) (hs : ∀ d ∈ s, 10^l ≤ d ∧ d < 10^(l+1)) :
      9^5 * (∑ d ∈ s, digProd d) ≤ R*5^j*9^l := by
    apply four_scaled hm hc hk rowOK hd
    intro d h
    obtain ⟨v,w⟩ := hs d h
    refine ⟨w,fun hl => ?_⟩
    cases l with
    | zero => omega
    | succ l =>
      rw [Nat.succ_sub_one, mem_Ico, Nat.le_div_iff_mul_le (by positivity),
        Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ',
        show 100*10^l=10^(l+1+1) by ring]
      exact ⟨v,w⟩
  induction l generalizing j s with
  | zero =>
    have u := layer hk s hd (fun d h => ⟨Nat.pos_of_dvd_of_pos (hd d h) hm,hs d h⟩)
    linarith only [u, Nat.zero_le (R*5^j)]
  | succ l ih =>
    have upper := layer hk (s.filter (fun d => ¬ d < 10^(l+1)))
      (fun d h => hd d (mem_filter.mp h).1)
      (fun d h => ⟨le_of_not_gt (mem_filter.mp h).2, hs d (mem_filter.mp h).1⟩)
    have lower := ih (j+1) (by rwa [show l+(j+1)+3=l+1+j+3 by omega])
      (s.filter (fun d => d < 10^(l+1))) (fun d h => hd d (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2)
    rw [← sum_filter_add_sum_filter_not s (fun d => d < 10^(l+1)) digProd]
    rw [pow_succ 5] at lower
    rw [pow_succ 9 l] at upper ⊢
    linarith only [lower,upper]


/-- Full cofactor tail used by the four-digit verifier. Here K=l+j+3
and J=j+3. Both row certificates depend only on c and B. -/
theorem four_tail {m c B R U l j : ℕ} (hm : 0 < m) (hc : 0 < c)
    (hk : m < c*10^(l+j+3)) (hb : c ≤ 10*B)
    (full : FourRow c R (Ico 10 100))
    (first : FourRow c U ((Ico 10 100).filter (fun a => a*B < 10*c)))
    (s : Finset ℕ) (hd : ∀ d ∈ s, d ∣ m)
    (hq : ∀ d ∈ s, d*(B*10^(j+3)) ≤ m) :
    4*9^5 * (∑ d ∈ s, digProd d) ≤ (4*U+5*R)*5^j*9^l := by
  have cut (d : ℕ) (h : d ∈ s) : d*B < c*10^l := by
    apply Nat.lt_of_mul_lt_mul_right (a := 10^(j+3))
    rw [Nat.mul_assoc, Nat.mul_assoc c, ← pow_add, ← Nat.add_assoc]
    exact (hq d h).trans_lt hk
  have high {e : ℕ} (hke : m < c*10^(e+j+3)) (t : Finset ℕ)
      (hdt : ∀ d ∈ t, d ∣ m)
      (hct : ∀ d ∈ t, 10^e ≤ d ∧ d*B < c*10^e) :
      9^5 * (∑ d ∈ t, digProd d) ≤ U*5^j*9^e := by
    apply four_scaled hm hc hke first hdt
    intro d h
    obtain ⟨low,up⟩ := hct d h
    have len : d < 10^(e+1) := by
      apply Nat.lt_of_mul_lt_mul_right (a := B)
      exact up.trans_le ((Nat.mul_le_mul_right _ hb).trans_eq (by ring))
    refine ⟨len, fun he => ?_⟩
    cases e with
    | zero => omega
    | succ e =>
      rw [Nat.succ_sub_one, mem_filter, mem_Ico, Nat.le_div_iff_mul_le (by positivity),
        Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ',
        show 100*10^e=10^(e+1+1) by ring]
      refine ⟨⟨low,len⟩,?_⟩
      apply Nat.lt_of_mul_lt_mul_right (a := 10^e)
      rw [show d/10^e*B*10^e=d/10^e*10^e*B by ring,
        show 10*c*10^e=c*10^(e+1) by ring]
      exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans_lt up
  cases l with
  | zero =>
    have u := high hk s hd (fun d h => ⟨Nat.pos_of_dvd_of_pos (hd d h) hm,cut d h⟩)
    linarith only [u, Nat.zero_le (R*5^j)]
  | succ l =>
    have upper := high hk (s.filter (fun d => ¬ d < 10^(l+1)))
      (fun d h => hd d (mem_filter.mp h).1)
      (fun d h => ⟨le_of_not_gt (mem_filter.mp h).2, cut d (mem_filter.mp h).1⟩)
    have lower := four_below hm hc full l (j+1)
      (by rwa [show l+(j+1)+3=l+1+j+3 by omega])
      (s.filter (fun d => d < 10^(l+1))) (fun d h => hd d (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2)
    rw [← sum_filter_add_sum_filter_not s (fun d => d < 10^(l+1)) digProd]
    rw [pow_succ 5] at lower
    rw [pow_succ 9 l] at upper ⊢
    linarith only [lower,upper]

end RecordPacking
