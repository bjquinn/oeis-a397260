import RangeLaw
namespace RecordPacking.Strips
open Finset OMA.S_oeis_a397260

def base : ℕ := 2^26
def place (i : ℕ) := (1:ℕ) <<< (26*i)
def repunit (n : ℕ) := (place n-1)/(base-1)
def total (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => f a
  | k+1 => total f a k + total f (a+2^k) k

def last (q r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => last q r n + (r+n) * place (q*n)

def block : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, q, a, n => Short.fast 5 (a/10) * last q (a%10) n
  | k+1, q, a, n =>
    let b := min n (10-a%10)
    let u := (n-b)/10
    let v := (n-b)%10
    let x := a/10+1
    Short.fast 5 (a/10) * last q (a%10) b +
    (if n = b then 0 else
      place (q*b) * (
        (if u = 0 then 0 else last q 0 10 * block k (q*10) x u) +
        (if v = 0 then 0 else Short.fast 5 (x+u) * place (q*10*u) * last q 0 v)))

def W : ℕ := 8000
def low (L d : ℕ) :=
  if d > 999 then 0 else
  let n := (L+W)/d - L/d
  Short.fast 4 d * place (d-L%d) * ((place (d*n)-1)/(place d-1))

def high (L q : ℕ) :=
  let a := max 1000 (L/q+1)
  let n := (L+W)/q+1-a
  if n = 0 then 0 else place (q*a-L) * block 5 q a n

def value (L : ℕ) := total (low L) 1 10 + total (high L) 1 11

def test (z n t : ℕ) : Bool :=
  decide ((n ≤ W → z / place n % base = t) ∧
    ((z + (base/2-t)*repunit (min n (W+1))) &&& (base/2 * repunit (min n (W+1)))) = 0)

end RecordPacking.Strips


namespace RecordPacking.Strips
open Finset OMA.S_oeis_a397260
theorem place_eq (i : ℕ) : place i = base^i := by
  rw [place, Nat.shiftLeft_eq, one_mul, pow_mul]
  rfl

theorem place_add (a b : ℕ) : place (a+b) = place a * place b := by
  simp only [place_eq, pow_add]

theorem place_pos (a : ℕ) : 0 < place a := by
  rw [place_eq]; exact pow_pos (by decide : 0 < base) _

theorem fast_eq {n k : ℕ} (hn : n < 10^(k+1)) : Short.fast k n = digProd n := by
  have sm (a : ℕ) (ha : a < 10) : max 1 a = digProd a := by
    by_cases z : a=0
    · subst a; decide
    rw [single_dp a (mem_Ico.mpr ⟨by omega,ha⟩)]; omega
  induction k generalizing n with
  | zero => exact sm n hn
  | succ k ih =>
    rw [Short.fast]
    split
    next h => exact sm _ h
    next h =>
      have he := digProd_append (show 0<n/10 by omega) (Nat.mod_lt n (by decide : 0 < 10))
      rw [Nat.div_add_mod'] at he
      rw [he,ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr hn)]

theorem total_eq (f : ℕ → ℕ) (a k : ℕ) :
    total f a k = ∑ d ∈ Ico a (a+2^k), f d := by
  induction k generalizing a with
  | zero => simp [total]
  | succ k ih =>
    rw [total,ih,ih, sum_Ico_consecutive _ (Nat.le_add_right a (2^k))
      (Nat.le_add_right (a+2^k) (2^k))]
    rw [pow_succ,show a+2^k+2^k=a+2^k*2 by omega]

def seq (q a n : ℕ) := ∑ i ∈ range n, digProd (a+i) * place (q*i)

theorem seq_add (q a n k : ℕ) : seq q a (n+k) =
    seq q a n + place (q*n) * seq q (a+n) k := by
  unfold seq
  rw [sum_range_add, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [mul_add,place_add, ← Nat.add_assoc]
  ring

theorem last_eq (q r n : ℕ) :
    last q r n = ∑ i ∈ range n, (r+i) * place (q*i) := by
  induction n with
  | zero => simp [last]
  | succ n ih => rw [last,ih,sum_range_succ]

theorem append_zero {a r : ℕ} (hp : 0 < a*10+r) (h : r < 10) :
    digProd (a*10+r) = r * digProd a := by
  by_cases z : a=0
  · subst a
    simp only [zero_mul,zero_add] at hp ⊢
    rw [single_dp r (mem_Ico.mpr ⟨hp,h⟩), show digProd 0 = 1 by decide, mul_one]
  exact digProd_append (by omega) h

theorem last_part {q a r n : ℕ} (ha : 0 < a*10+r) (hn : r+n ≤ 10) :
    seq q (a*10+r) n = digProd a * last q r n := by
  rw [seq,last_eq,mul_sum]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [add_assoc,append_zero (by omega : 0 < a*10 + (r+i)) (by omega)]
  ring

theorem tens (q a n : ℕ) (ha : 0 < a) :
    seq q (a*10) (10*n) = last q 0 10 * seq (q*10) a n := by
  induction n with
  | zero => simp [seq]
  | succ n ih =>
    rw [Nat.mul_succ 10 n,seq_add q (a*10) (10*n) 10,ih,show a*10+10*n=(a+n)*10+0 by ring,
      last_part (by omega : 0 < (a+n)*10+0) (by decide : 0+10 ≤ 10)]
    unfold seq
    rw [sum_range_succ]
    rw [show q*(10*n)=q*10*n by ring]
    ring

theorem block_eq (k q a n : ℕ) (ha : 0 < a) (hn : n ≤ 10^k)
    (hi : a+n < 2000000) : block k q a n = seq q a n := by
  induction k generalizing q a n with
  | zero =>
    rw [block,fast_eq (by omega : a/10 < 10^(5+1))]
    have x := last_part (q:=q) (a:=a/10) (r:=a%10) (n:=n) (by omega) (by omega)
    rw [Nat.div_add_mod'] at x
    exact x.symm
  | succ k ih =>
    let r := a%10
    let b := min n (10-r)
    let u := (n-b)/10
    let v := (n-b)%10
    let x := a/10+1
    have ha' : 0 < x := by unfold x; omega
    have h0 : r < 10 := Nat.mod_lt _ (by decide)
    have h1 : b ≤ n := min_le_left _ _
    have h2 : r+b ≤ 10 := by unfold b; omega
    have h3 : v < 10 := Nat.mod_lt _ (by decide)
    have h4 : n = b+(10*u+v) := by unfold v u; omega
    have hh : u ≤ 10^k := by
      rw [pow_succ'] at hn
      omega
    have ht : x+u < 10^(5+1) := by unfold x; omega
    have first := last_part (q:=q) (a:=a/10) (r:=a%10) (n:=b) (by omega) h2
    rw [Nat.div_add_mod'] at first
    rw [block,fast_eq (by omega : a/10 < 10^(5+1))]
    change digProd (a/10)*last q r b +
      (if n=b then 0 else place (q*b) * ((if u=0 then 0 else last q 0 10 * block k (q*10) x u) +
      (if v=0 then 0 else Short.fast 5 (x+u) * place (q*10*u) * last q 0 v))) = seq q a n
    rw [← first]
    by_cases eq : n=b
    · rw [if_pos eq,add_zero,← eq]
    have he : a+b=x*10 := by unfold x b r; unfold b r at eq; omega
    have ten : (if u=0 then 0 else last q 0 10 * block k (q*10) x u) =
        seq q (x*10) (10*u) := by
      split
      next h => simp [h,seq]
      next => rw [tens _ _ _ ha',ih _ _ _ ha' hh (by omega)]
    have rest : (if v=0 then 0 else Short.fast 5 (x+u) * place (q*10*u) * last q 0 v) =
        place (q*(10*u)) * seq q (x*10+10*u) v := by
      split
      next h => simp [h,seq]
      next =>
        rw [fast_eq ht,show x*10+10*u=(x+u)*10+0 by ring,
          last_part (by omega : 0 < (x+u)*10+0) (by omega : 0+v ≤ 10)]
        ring
    rw [if_neg eq,ten,rest,← seq_add,← he,← seq_add,← h4]

end RecordPacking.Strips

namespace RecordPacking.Strips
open Finset OMA.S_oeis_a397260

theorem quotient_sum (d n : ℕ) (hd : 0 < d) :
    (place (d*n)-1)/(place d-1) = ∑ i ∈ range n, place (d*i) := by
  have h : 1 < place d := by
    rw [place_eq]
    exact one_lt_pow₀ (by decide : 1 < base) (by omega)
  induction n with
  | zero => simp [place_eq]
  | succ n ih =>
    have e (x : ℕ) (hx : 0 < x) : x*place d - 1 = x-1+x*(place d-1) := by
      have z : x*(place d-1)+x=x*place d := by
        rw [← Nat.mul_succ,show (place d-1).succ=place d by omega]
      omega
    rw [Nat.mul_succ d n,place_add,e _ (place_pos _),Nat.add_mul_div_right _ _ (by omega : 0 < place d-1),
        ih,sum_range_succ]

def piece (L d q : ℕ) := digProd d * place (q*d-L)

theorem low_eq {L d : ℕ} (hd : d ∈ Ico 1 1000) :
    low L d = ∑ q ∈ Ico (L/d+1) ((L+W)/d+1), piece L d q := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp hd
  have sub : L/d*d + L%d = L := Nat.div_add_mod' _ _
  have lt := Nat.mod_lt L lo
  rw [low,if_neg (by omega : ¬ d>999),fast_eq (by omega : d < 10^(4+1))]
  dsimp only
  rw [quotient_sum _ _ lo,
    sum_Ico_eq_sum_range, Nat.add_sub_add_right, mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  unfold piece
  rw [mul_assoc,← place_add]
  have hx : (L/d+1+i)*d=L/d*d+d+d*i := by ring
  rw [hx,show d-L%d+d*i=L/d*d+d+d*i-L by omega]

theorem high_eq {L q : ℕ} (hq : 0 < q) (hb : L+W ≤ 1600000) :
    high L q = ∑ d ∈ Ico (max 1000 (L/q+1)) ((L+W)/q+1), piece L d q := by
  let a := max 1000 (L/q+1)
  let n := (L+W)/q+1-a
  have low : 0 < a := by unfold a; omega
  have pos : L < a*q := (Nat.div_lt_iff_lt_mul hq).mp (by unfold a; omega)
  have bd : n ≤ W := by
    by_cases h : a ≤ (L+W)/q
    · have ht := Nat.div_mul_le_self (L+W) q
      have hx := Nat.mul_le_mul_right q (show a+n ≤ (L+W)/q+1 by unfold n; omega)
      have z : ((L+W)/q+1)*q=(L+W)/q*q+q := by ring
      have z' : (a+n)*q=a*q+(n-1)*q+q := by
        have h1 : 0<n := by unfold n; omega
        rw [add_mul,add_assoc,← Nat.succ_mul,show (n-1).succ=n by omega]
      have zz := Nat.le_mul_of_pos_right (n-1) hq
      omega
    · unfold n; omega
  have hi : a+n < 2000000 := by
    have := Nat.div_le_self (L+W) q
    have := Nat.div_le_self L q
    unfold n a
    omega
  rw [sum_Ico_eq_sum_range]
  change (if n=0 then 0 else place (q*a-L)*block 5 q a n) =
    ∑ i ∈ range n, piece L (a+i) q
  split
  next he => simp [he]
  next =>
    rw [block_eq _ _ _ _ low (bd.trans (by decide : W ≤ 10^5)) hi, seq,mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    have hh : q*a ≥ L := by rw [mul_comm]; omega
    unfold piece
    rw [mul_add,show q*a+q*i-L=q*a-L+q*i by omega,place_add]
    ring

end RecordPacking.Strips

namespace RecordPacking.Strips
open Finset OMA.S_oeis_a397260

def oneDiv (L d : ℕ) := ∑ q ∈ Ico (L/d+1) ((L+W)/d+1), piece L d q

theorem all_multiples (L d : ℕ) (hd : 0 < d) :
    oneDiv L d =
    ∑ i ∈ Ico 1 (W+1), if d ∣ L+i then digProd d * place i else 0 := by
  unfold oneDiv
  rw [← sum_filter]
  have bounds (q : ℕ) (h : q ∈ Ico (L/d+1) ((L+W)/d+1)) : L < q*d ∧ q*d ≤ L+W := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp h
    exact ⟨(Nat.div_lt_iff_lt_mul hd).mp lo,(Nat.le_div_iff_mul_le hd).mp (by omega)⟩
  apply sum_bij (fun q _ => q*d-L)
  · intro q h
    obtain ⟨l,u⟩ := bounds q h
    rw [mem_filter,mem_Ico]
    exact ⟨⟨by omega,by omega⟩,by rw [Nat.add_sub_of_le l.le]; exact dvd_mul_left _ _⟩
  · intro a ha b hb he
    have := bounds a ha
    have := bounds b hb
    apply Nat.eq_of_mul_eq_mul_right hd
    omega
  · intro i h
    rw [mem_filter,mem_Ico] at h
    have e := Nat.div_mul_cancel h.2
    refine ⟨(L+i)/d,mem_Ico.mpr ⟨?_,?_⟩,by omega⟩
    · exact (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
    · exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr (by omega))
  · intro q h
    rfl

theorem small_sum (L : ℕ) :
    total (low L) 1 10 = ∑ d ∈ Ico 1 1000, oneDiv L d := by
  rw [total_eq,← sum_Ico_consecutive (low L) (by decide : 1 ≤ (1000:ℕ))
    (by decide : (1000:ℕ) ≤ 1+2^10)]
  have z : ∑ d ∈ Ico 1000 (1+2^10), low L d = 0 := by
    refine sum_eq_zero (fun d hd => ?_)
    have := (mem_Ico.mp hd).1
    rw [low, if_pos (by omega)]
  rw [z,add_zero]
  exact sum_congr rfl (fun d hd => low_eq hd)

theorem high_on {L q D : ℕ} (hq : 0 < q) (hb : L+W ≤ 1600000) (hd : L+W < D) :
    high L q = ∑ d ∈ Ico 1000 D, if L < q*d ∧ q*d ≤ L+W then piece L d q else 0 := by
  have he : (Ico 1000 D).filter (fun d => L < q*d ∧ q*d ≤ L+W) =
      Ico (max 1000 (L/q+1)) ((L+W)/q+1) := by
    ext d
    have b := Nat.div_le_self (L+W) q
    rw [mem_filter,mem_Ico,mem_Ico,Nat.mul_comm q, ← Nat.div_lt_iff_lt_mul hq,
      ← Nat.le_div_iff_mul_le hq]
    omega
  rw [← sum_filter,he]
  exact high_eq hq hb

theorem high_across (L Q d : ℕ) (hd : 1000 ≤ d) (hc : L+W < 1000*(Q+1)) :
    (∑ q ∈ Ico 1 (Q+1), if L < q*d ∧ q*d ≤ L+W then piece L d q else 0) = oneDiv L d := by
  have pos : 0 < d := by omega
  have cut : (L+W)/d < Q+1 := by
    rw [Nat.div_lt_iff_lt_mul pos]
    exact hc.trans_le ((mul_comm 1000 (Q+1)).le.trans (Nat.mul_le_mul_left _ hd))
  have e : (Ico 1 (Q+1)).filter (fun q => L < q*d ∧ q*d ≤ L+W) =
      Ico (L/d+1) ((L+W)/d+1) := by
    ext q
    rw [mem_filter,mem_Ico,mem_Ico,← Nat.div_lt_iff_lt_mul pos,← Nat.le_div_iff_mul_le pos]
    constructor
    · rintro ⟨_,h1,h2⟩
      exact ⟨h1,Nat.lt_succ_of_le h2⟩
    · rintro ⟨l,r⟩
      exact ⟨⟨Nat.le_trans (Nat.succ_pos _) l, lt_of_le_of_lt (Nat.le_of_lt_succ r) cut⟩,l,Nat.le_of_lt_succ r⟩
  rw [← sum_filter,e]
  rfl

theorem high_sum {L D k : ℕ} (hb : L+W ≤ 1600000) (hd : L+W < D)
    (hc : L+W < 1000*(2^k+1)) :
    total (high L) 1 k = ∑ d ∈ Ico 1000 D, oneDiv L d := by
  rw [total_eq,add_comm 1 (2^k)]
  have hh (q : ℕ) (h : q ∈ Ico 1 (2^k+1)) := high_on (mem_Ico.mp h).1 hb hd
  rw [sum_congr rfl hh, sum_comm]
  exact sum_congr rfl (fun d h => high_across _ _ _ (mem_Ico.mp h).1 hc)

theorem sum_actual {L D : ℕ} (hd : L+W < D) :
    (∑ d ∈ Ico 1 D, oneDiv L d) = ∑ i ∈ Ico 1 (W+1), A (L+i)*place i := by
  have step (d : ℕ) (hd : d ∈ Ico 1 D) := all_multiples L d (mem_Ico.mp hd).1
  rw [sum_congr rfl step,sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  obtain ⟨l,u⟩ := mem_Ico.mp hi
  have de : (Ico 1 D).filter (fun d => d ∣ L+i) = (L+i).divisors := by
    ext d
    rw [mem_filter,mem_Ico,Nat.mem_divisors]
    constructor
    · exact fun h => ⟨h.2,by omega⟩
    · intro h
      have := Nat.le_of_dvd (by omega : 0 < L+i) h.1
      exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by omega),by omega⟩,h.1⟩
  rw [← sum_filter,de,A,sum_mul]

theorem value_eq {L : ℕ} (hb : L+W ≤ 1600000) :
    value L = ∑ i ∈ Ico 1 (W+1), A (L+i)*place i := by
  let D := L+W+1001
  have hd : L+W < D := by unfold D; omega
  have hu : 1000 ≤ D := by unfold D; omega
  rw [value,small_sum, high_sum (by omega : L+W ≤ 1600000) hd (by omega : L+W < 1000*(2^11+1)),
    sum_Ico_consecutive _ (by decide : 1 ≤ (1000:ℕ)) hu]
  exact sum_actual hd

end RecordPacking.Strips

namespace RecordPacking.Strips

def targets : List (ℕ × ℕ) := [(6,12),(12,18),(48,72),(78,110),(96,132),(156,156),(588,669),(798,933),(996,942),(1596,1361),(5988,5256),(7998,7442),(9996,9119),(15996,10062),(59988,47160),(79998,63894),(99996,72038),(99998,78735),(159996,86898),(599988,424296),(799998,562031),(999996,631266),(999998,711383),(1599996,759783)]

def tests (L : ℕ) : Bool := targets.all (fun a => decide (a.1 ≤ L) || test (value L) (a.1-L) a.2)

end RecordPacking.Strips
