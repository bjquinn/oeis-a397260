import Summation

/-!
A length-independent arithmetic certificate for the five A397260 claims.
A prefix through 16 places and a suffix of four places suffice. Every
cofactor below 200000000 has a positive high part. One further variable
records which of the last twelve offsets, if any, is possible.
-/
namespace RecordPacking
open Finset OMA.S_oeis_a397260

/-- A single cofactor bound. The factor of 9 allows exact accounting
for a missing nine. A padded ending is tested even for non-coprime q. -/
def allowance (p r c e q : ℕ) : ℕ :=
  (range (10^4)).sup fun y =>
    if q*y % (10^4) = r then
      (if q*(p/q+1)=c*10^16 ∧ q*(10^4-y) ≤ e then 8 else 9) *
        digProd (p/q) * chunk 4 y
    else 0

def paired (p r c e : ℕ) : ℕ :=
  let z := allowance p r c e 1 + allowance p r c e 2
  if c=10 ∧ 9*10^16 ≤ p ∧ r%10=8 ∧ 2 ≤ e then min z (88*9^20) else z

theorem projection {m p r c e q l : ℕ}
    (hp : p=m/10^(4+l)) (hr : r=m%10^4)
    (he : m+e < c*10^(20+l)) (hq : 0 < q) (hqp : q ≤ p) :
    9*via m q ≤ allowance p r c e q * 9^l := by
  unfold via
  split
  next hdiv =>
    let d := m/q
    let y := d%10^4
    have hqd : q*d=m := Nat.mul_div_cancel' hdiv
    have hi : d / 10^(4+l) = p/q := by
      unfold d
      rw [hp, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm q]
    have hx : 0 < p/q := Nat.div_pos hqp hq
    have hd : 10^4 ≤ d := by
      have h : 1 ≤ d/10^(4+l) := by rw [hi]; exact hx
      rw [Nat.le_div_iff_mul_le (by positivity), one_mul] at h
      exact (Nat.pow_le_pow_right (by decide) (by omega : 4 ≤ 4+l)).trans h
    have hs : q*y % 10^4 = r := by unfold y; rw [Nat.mul_mod_mod,hqd,hr]
    have b := le_sup (f := fun u =>
        if q*u % (10^4) = r then
          (if q*(p/q+1)=c*10^16 ∧ q*(10^4-u) ≤ e then 8 else 9) *
            digProd (p/q) * chunk 4 u
        else 0) (mem_range.mpr (Nat.mod_lt d (by decide : 0 < 10^4)))
    change (if q*y % (10^4) = r then
        (if q*(p/q+1)=c*10^16 ∧ q*(10^4-y) ≤ e then 8 else 9) *
          digProd (p/q) * chunk 4 y else 0) ≤ allowance p r c e q at b
    rw [if_pos hs] at b
    refine le_trans ?_ (Nat.mul_le_mul_right (9^l) b)
    change 9*digProd d ≤ _
    split
    next hx' =>
      have t : q*d+e < q*((p/q+1)*10^(4+l)) := by
        rw [hqd, ← mul_assoc, hx'.1, mul_assoc, ← pow_add, ← Nat.add_assoc]
        exact he
      exact offset_save hx hd hi t hx'.2
    next =>
      have u := digProd_suffix_bound (d/10^4) l
      have eq : d/10^4/10^l=p/q := by rw [← hi,pow_add,← Nat.div_div_eq_div_mul]
      rw [eq] at u
      rw [chunk_spec 4 d hd]
      unfold y
      exact (Nat.mul_le_mul_left 9 (Nat.mul_le_mul_right _ u)).trans_eq (by ring)
  next => simp

theorem pair_projection {m p r c e l : ℕ}
    (hp : p=m/10^(4+l)) (hr : r=m%10^4)
    (he : m+e < c*10^(20+l)) (h2 : 2 ≤ p) :
    9*(via m 1+via m 2) ≤ paired p r c e * 9^l := by
  have b := Nat.add_le_add (projection hp hr he (by decide : 0 < 1) (by omega))
    (projection hp hr he (by decide : 0 < 2) h2)
  rw [← add_mul, ← mul_add] at b
  unfold paired
  dsimp only
  split
  next h =>
    obtain ⟨rfl,lo,tailH,off⟩ := h
    have low : 9*10^(19+l+1) ≤ m := by
      rw [hp,Nat.le_div_iff_mul_le (by positivity)] at lo
      exact (by convert lo using 1; ring)
    have high : m+2 < 10*10^(19+l+1) := by
      rw [show 19+l+1 = 20+l by omega]
      omega
    have last : m%10=8 := by
      rw [hr, Nat.mod_mod_of_dvd m (by decide : 10 ∣ 10^4)] at tailH
      exact tailH
    have key := joint_bound low high last
    have even : 2 ∣ m := ⟨m/10*5+4,by omega⟩
    have u : 9*(via m 1+via m 2) ≤ 88*9^20 * 9^l := by
      simp only [via, if_pos even, if_pos (one_dvd m),Nat.div_one]
      exact (Nat.mul_le_mul_left 9 key).trans_eq (by ring)
    rcases min_choice (allowance p r 10 e 1 + allowance p r 10 e 2) (88*9^20) with h|h
    · rw [h]; exact b
    · rw [h]; exact u
  next => exact b

/-- An integer comparison on a projected input. Lifts to arbitrarily
many middle digits. The exponent j is the cutoff exponent minus 3. -/
def ProjectedTest (p r c e T : ℕ) : Prop :=
  ∃ B j R U : ℕ, 1 ≤ B ∧ B ≤ 2 ∧ c ≤ 10*B ∧ j ≤ 5 ∧
    FourRow c R (Ico 10 100) ∧
    FourRow c U ((Ico 10 100).filter (fun a => a*B < 10*c)) ∧
    4*9^5 * (paired p r c e + ∑ q ∈ Ico 3 (B*10^(j+3)), allowance p r c e q) +
      9*((4*U+5*R)*5^j*9^(17-j)) < 4*9^5*9*(T*9^18)

theorem projected_bound {m p r c e l T : ℕ}
    (hm : 0 < m) (hc : 0 < c) (hp : p=m/10^(4+l)) (hr : r=m%10^4)
    (he : m+e < c*10^(20+l)) (hs : 10^16 ≤ p)
    (cert : ProjectedTest p r c e T) :
    A m < T*9^(18+l) := by
  obtain ⟨B,j,R,U,hB,hB',hbc,hj,full,first,margin⟩ := cert
  have low : 3 ≤ B*10^(j+3) := by
    have v : (10:ℕ)^3 ≤ 10^(j+3) := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.le_mul_of_pos_left (10^(j+3)) hB
    omega
  have high : B*10^(j+3) ≤ p := by
    have v : (10:ℕ)^(j+3) ≤ 10^8 := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.mul_le_mul hB' v).trans (le_trans (by decide : 2*10^8 ≤ 10^16) hs)
  have hk : m < c*10^(17-j+l+j+3) := by
    rw [show 17-j+l+j+3=20+l by omega]
    exact (Nat.le_add_right _ _).trans_lt he
  refine verify_piece hm hc hk hbc low full first (fun q => allowance p r c e q * 9^l)
    (pair_projection hp hr he (by omega)) ?_ ?_
  · intro q h
    obtain ⟨a,b⟩ := mem_Ico.mp h
    exact projection hp hr he (by omega) (b.le.trans high)
  · rw [← sum_mul]
    convert Nat.mul_lt_mul_of_pos_right margin (by positivity : 0 < 9^l) using 1 <;> ring

/-- Only the last 12 integers of any leading interval require a
distinction based on the exact offset. -/
theorem near {m p r c e l : ℕ} (hp : p=m/10^(4+l)) (hr : r=m%10^4)
    (he : m+e+1 = c*10^(20+l)) (hs : e < 12) :
    p+1=c*10^16 ∧ r+e+1=10^4 := by
  have hl : 10^4 ≤ 10^(4+l) := Nat.pow_le_pow_right (by decide) (by omega)
  have hh : 0 < 10^(4+l) := by omega
  constructor
  · have h : m+e+1 = c*10^16*10^(4+l) := by rw [he]; ring
    have lo : p*10^(4+l) ≤ m := by rw [hp]; exact Nat.div_mul_le_self _ _
    have hi : m < (p+1)*10^(4+l) := by
      rw [← Nat.div_lt_iff_lt_mul hh, hp]; omega
    rcases lt_trichotomy (p+1) (c*10^16) with a|a|a
    · have z := Nat.mul_le_mul_right (10^(4+l)) (show p+1+1 ≤ c*10^16 by omega)
      rw [Nat.succ_mul] at z
      omega
    · exact a
    · have z := Nat.mul_le_mul_right (10^(4+l)) (show c*10^16 ≤ p by omega)
      omega
  · have h : m+e+1 = c*10^(16+l)*10^4 := by rw [he]; ring
    have u := congrArg (fun x => x % 10^4) h
    rw [Nat.mul_mod_left] at u
    omega

/-- The exponent is absent from the upper-bound tests. The test is
only imposed on realizable near-boundary prefixes and suffixes. -/
def CoverFor (a b T : ℕ) : Prop :=
  ∀ c : ℕ, 2 ≤ c → c ≤ a → ∀ p : ℕ, (c-1)*10^16 ≤ p → p < c*10^16 →
    ∀ r : ℕ, r < 10^4 → ∀ e : ℕ, e ≤ 12 → (c = a → b ≤ e) →
      (e < 12 → p+1=c*10^16 ∧ r+e+1=10^4) → ProjectedTest p r c e T

theorem compare_large {a b T l m : ℕ} (hb : b ≤ 12) (hT : 582 ≤ T)
    (cover : CoverFor a b T) (hm : 0 < m) (lt : m < a*10^(20+l)-b) :
    A m < T*9^(18+l) := by
  by_cases short : m < 10^(20+l)
  · have s := global_bound hm short
    rw [show 20+l=2+(18+l) by omega, pow_add] at s
    have t := Nat.mul_le_mul_right (9^(18+l)) hT
    have pos : 0 < 9^(18+l) := by positivity
    omega
  let p := m/10^(4+l)
  let r := m%10^4
  let c := p/10^16+1
  have hp : p=m/10^(4+l) := rfl
  have hr : r=m%10^4 := rfl
  have hl : 0 < 10^(4+l) := by positivity
  have hs : 10^16 ≤ p := by
    rw [hp,Nat.le_div_iff_mul_le hl,← pow_add, show 16+(4+l)=20+l by omega]
    exact le_of_not_gt short
  have hc : 2 ≤ c := by unfold c; omega
  have hpc : (c-1)*10^16 ≤ p := by unfold c; omega
  have hcp : p < c*10^16 := by unfold c; omega
  have hmul (x : ℕ) : x*10^(20+l)=x*10^16*10^(4+l) := by ring
  have um : m < c*10^(20+l) := by
    rw [hmul,← Nat.div_lt_iff_lt_mul hl]
    exact hcp
  have ca : c ≤ a := by
    have u : p < a*10^16 := by
      rw [hp,Nat.div_lt_iff_lt_mul hl, ← hmul]
      omega
    unfold c; omega
  let e := min 12 (c*10^(20+l)-m-1)
  have he : m+e < c*10^(20+l) := by unfold e; omega
  have hcap : e ≤ 12 := min_le_left _ _
  have eqC : c = a → b ≤ e := by
    intro u
    unfold e
    rw [u]
    omega
  have hn (h : e < 12) : p+1=c*10^16 ∧ r+e+1=10^4 := by
    apply near hp hr _ h
    unfold e at h ⊢
    omega
  have cert := cover c hc ca p hpc hcp r (Nat.mod_lt _ (by decide)) e hcap eqC hn
  exact projected_bound hm (by omega) hp hr he hs cert

/-- Directly tested finite comparisons below the projected range. -/
def InitialRange : Prop :=
  (∀ k : ℕ, k < 20 → IsRecord (8*10^k-2)) ∧
  (∀ k : ℕ, k < 20 → IsRecord (16*10^k-4)) ∧
  (∀ k : ℕ, 1 ≤ k → k < 21 → IsRecord (10^k-4)) ∧
  (∀ k : ℕ, 1 ≤ k → k < 20 → IsRecord (6*10^k-12)) ∧
  (∀ k : ℕ, 5 ≤ k → k < 21 → IsRecord (10^k-2))

/-- Sufficient tests at fixed precision, without an unbounded exponent. -/
def ProjectedCertificate : Prop :=
  InitialRange ∧ CoverFor 8 2 747 ∧
  CoverFor 16 4 1017 ∧
  CoverFor 10 4 846 ∧
  CoverFor 6 12 582 ∧
  CoverFor 10 2 972

theorem certificate_suffices (cert : ProjectedCertificate) : Target := by
  rcases cert with ⟨⟨s1,s2,s3,s4,s5⟩,c1,c2,c3,c4,c5⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro k
    by_cases early : k < 20
    · exact s1 k early
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt early)
    have pos : 1 ≤ 10^(20+l) := by exact pow_pos (by decide : 0 < 10) _
    refine ⟨by omega,?_⟩
    intro m hm mlt
    apply lt_of_lt_of_le (compare_large (by decide) (by decide) c1 hm mlt)
    have v := lower_eight (19+l)
    rw [show 19+l+1=20+l by omega] at v
    rw [show 19+l=18+l+1 by omega, pow_add 9 (18+l)] at v
    omega
  · intro k
    by_cases early : k < 20
    · exact s2 k early
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt early)
    have pos : 1 ≤ 10^(20+l) := by exact pow_pos (by decide : 0 < 10) _
    refine ⟨by omega,?_⟩
    intro m hm mlt
    apply lt_of_lt_of_le (compare_large (by decide) (by decide) c2 hm mlt)
    have v := lower_sixteen (19+l)
    rw [show 19+l+1=20+l by omega] at v
    rw [show 19+l=18+l+1 by omega, pow_add 9 (18+l)] at v
    omega
  · intro k h
    by_cases early : k < 21
    · exact s3 k (by omega) early
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt early)
    rw [show 21+l=20+l+1 by omega, pow_succ']
    have pos : 1 ≤ 10^(20+l) := by exact pow_pos (by decide : 0 < 10) _
    refine ⟨by omega,?_⟩
    intro m hm mlt
    apply lt_of_lt_of_le (compare_large (by decide) (by decide) c3 hm mlt)
    have v := lower_four (19+l)
    rw [show 19+l+2=20+l+1 by omega, pow_succ' 10 (20+l)] at v
    rw [show 19+l=18+l+1 by omega, pow_add 9 (18+l)] at v
    omega
  · intro k h
    by_cases early : k < 20
    · exact s4 k (by omega) early
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt early)
    have pos : 1 ≤ 10^(20+l) := by exact pow_pos (by decide : 0 < 10) _
    have big : 10^2 ≤ 10^(20+l) := Nat.pow_le_pow_right (by decide) (by omega)
    refine ⟨by omega,?_⟩
    intro m hm mlt
    apply lt_of_lt_of_le (compare_large (by decide) (by decide) c4 hm mlt)
    have v := lower_six (18+l)
    rw [show 18+l+2=20+l by omega] at v
    omega
  · intro k h
    by_cases early : k < 21
    · exact s5 k (by omega) early
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt early)
    rw [show 21+l=20+l+1 by omega, pow_succ']
    have pos : 1 ≤ 10^(20+l) := by exact pow_pos (by decide : 0 < 10) _
    refine ⟨by omega,?_⟩
    intro m hm mlt
    apply lt_of_lt_of_le (compare_large (by decide) (by decide) c5 hm mlt)
    have v := lower_two (20+l)
    rw [show 20+l+1=20+l+1 by omega, pow_succ' 10 (20+l)] at v
    rw [show 9^(20+l)=9^(18+l)*9^2 by rw [← pow_add,show 18+l+2=20+l by omega]] at v
    omega

end RecordPacking
