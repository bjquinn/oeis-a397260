import TinyRows
namespace RecordPacking.Short
open Finset OMA.S_oeis_a397260

/-- One base-128 code per pair a=10..99, in increasing significance.
v/3 selects a table and v%3 chooses how many low digits to discard. -/
def codes (k : ℕ) : ℕ :=
  if k = 2 then 0x1f3e7cf9f3e70e1c3870e1c356ad5ab264c992f5ebd7ac58b162952a53264c81020408101d3a74e9a3468d172e50a49932470b162c4080a142c686f5ebd04dda3162b95a84a7cf9c32589c8141c23c else
  if k = 3 then 0x193264bd7af5ebd62c58b162952a53264c9902040810204080e9d3a74d1a3468d172e5ca1493264c9923858b16204080a142c6870debd7a0813768d18ae5cad4253e7cf9c3264b48902838484f00b0 else
  if k = 4 then 0x14a952a53264c990204081020408101d3a74e9d3468d1a345cb972850a4993264c9923858b162040810142850b1a1c37af5ebd0409bb468c572e56ad4254a7cf9c3864c96272068a0e1213c02cd6aa else
  if k = 5 then 0x102040810204074e9d3a74e9a3468d1a345cb972850a4993264c9923858b162c40810202850a142c6870e1bd7af5e8204dda3462c572e56ad4284a7cf9f3870c992c4e44814283848af1e3660b539e else
  if k = 6 then 0xe9d3a74e9a3468d1a345cb972e50a1493264c9932648e162c58b102040810142850a16343870debd7af410204dda3462c572e5cad5a84a94f9f3e7ce1c3264b13912050a0e102427805b305a9cf1b else
  if k = 7 then 0xd1a3468b972e5ca1428524c993264c9923858b162c58810204080a142850b1a1c386f5ebd7af410204ddbb468c58ae5cad5ab509529f3e7cf9c3864c962c4e44814283840915e3c02cd82d4e78f18 else
  if k = 8 then 0xb972850a1493264c9932648e1c2c58b162c40810204050a142858d1a1c386f5ebd7af410204ddbb468c58b15cb95ab56a14254a7cf9f3e70e193258b13912068a0e1c20484f1e0166c16a74878d95 else
  if k = 9 then 0x24c993264c9932470e162c58b162040810202850a142858d1a1c386f5ebd7af5e820409bb768d18b162b972b56ad4284a94f9f3e7ce1c3864c962c4e448902850708122c278f00b360b55243c6cc12 else
  if k = 10 then 0x24c9923870b162c58b102040810202850a142858d1a1c386f5ebd7af5e820409bb76ed1a3162c572e5cad5ab50a12a53e7cf9f3870e193258b13912240d141c384091613c78059b05aa921e3660a8c else
  if k = 11 then 0x58b162c58b102040810202850a142858d1a1c3870debd7af5ebd04081376edda3462c58ae5cb95ab56a14254a7cf9f3e7ce1c3864c992c4c9c8912050a0e1c2048509e3c02cd82d549cf1e366090c else
  if k = 12 then 0x58b102040810202850a142850b1a343870e1bd7af5ebd7a081026eddbb468d18b162b972e56ad5a8509529f3e7cf9f3870e193264b1627224481a285070e1024284f1e0166c16aa4e90f1b3054609 else
  if k = 13 then 0x40810202850a142850b1a343870e1bd7af5ebd7af410204ddbb768d1a3162c572e5cad5ab50a14254a7cf9f3e7ce1c3864c992c58993912240a141c384081214278f00b660b55274878f1b3048606 else
  if k = 14 then 0x4050a142850a16346870e1c37af5ebd7af5e8204081376edda3468c58b15cb972b56ad428509529f3e7cf9f3e70e1c3264c962c4e448903450a0e1c204090a13c7805b3360b55273c78d982a30486 else
  if k = 15 then 0x2850a142c68d0e1c386f5ebd7af5ebd04081026eddbb468d18b162b972e5cad5ab50a14254a7cf9f3e7cf9c3870c993258b1327224481a285070e102048509e3c02d99b05aa93a43c78d982430483 else
  if k = 16 then 0x2858d1a1c3870debd7af5ebd7af41020409bb76ed1a3462c58ae5cb972b56ad42850952a53e7cf9f3e70e1c3864c992c58993912240d1428387081024284f1e016ccd82d54a921e3c6cc151830303 else 0

def cap100 (k : ℕ) : ℕ :=
  if k = 2 then 765 else
  if k = 3 then 1130 else
  if k = 4 then 1472 else
  if k = 5 then 1843 else
  if k = 6 then 2237 else
  if k = 7 then 2651 else
  if k = 8 then 3059 else
  if k = 9 then 3462 else
  if k = 10 then 3880 else
  if k = 11 then 3249 else
  if k = 12 then 3598 else
  if k = 13 then 3863 else
  if k = 14 then 4264 else
  if k = 15 then 4529 else
  if k = 16 then 4913 else 0


def B (c : ℕ) := if c ≤ 10 then 1 else 2
def code (c a : ℕ) := codes c / 128^(a-10) % 128
def lowerPairs (c : ℕ) := (Ico 10 100).filter (fun a => a*B c < 10*c)
def total (c : ℕ) (L : Finset ℕ) := ∑ a ∈ L, wt a * cost (code c a)
def full (c : ℕ) := total c (Ico 10 100)
def top (c : ℕ) := total c (lowerPairs c)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem verified : ∀ c ∈ Ico 2 17,
    (∀ a ∈ Ico 10 100, code c a < 78 ∧ gap (code c a)*c ≤ a*a) ∧
    45*9^5 ≤ full c ∧ 45*9^5 ≤ top c ∧
    (4*top c+5*full c)*100 ≤ cap100 c * (4*45^2*405*9) := by decide +kernel

theorem double_digit {a : ℕ} (h : a ∈ Ico 10 100) : digProd a = wt a := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp h
  have v := digProd_append (show 0 < a/10 by omega) (Nat.mod_lt a (by decide : 0 < 10))
  rw [Nat.div_add_mod', single_dp (a/10) (mem_Ico.mpr ⟨by omega,by omega⟩)] at v
  exact v

theorem row_certificate {c : ℕ} {L : Finset ℕ}
    (hc : c ∈ Ico 2 17) (hs : L ⊆ Ico 10 100) (hmin : 45*9^5 ≤ total c L) :
    FourRow c (total c L) L := by
  classical
  have h := verified c hc
  have rows (a : ℕ) (ha : a ∈ L) :=
    composite (code c a) (h.1 a (hs ha)).1
  have hcert (a : ℕ) (ha : a ∈ L) :=
    realize_bound (rows a ha).1 (rows a ha).2
  let f (a : ℕ) := if ha : a ∈ L then Classical.choose (hcert a ha) else fun _ => 0
  refine ⟨hmin,fun a => gap (code c a), f,?_,?_,?_⟩
  · intro a ha
    have := (mem_Ico.mp (hs ha)).1
    exact ⟨by omega, (rows a ha).1, (h.1 a (hs ha)).2⟩
  · intro a ha
    dsimp only [f]
    rw [dif_pos ha]
    exact (Classical.choose_spec (hcert a ha)).2
  · apply sum_le_sum
    intro a ha
    dsimp only [f]
    rw [dif_pos ha, double_digit (hs ha)]
    exact Nat.mul_le_mul_left _ (Classical.choose_spec (hcert a ha)).1

/-- Both exact FourRow witnesses and all 15 rounded constants, simultaneously. -/
theorem fifteen_rows (c : ℕ) (hc : c ∈ Ico 2 17) :
    FourRow c (full c) (Ico 10 100) ∧
    FourRow c (top c) ((Ico 10 100).filter (fun a => a*B c < 10*c)) ∧
    (4*top c+5*full c)*100 ≤ cap100 c * (4*45^2*405*9) := by
  have h := verified c hc
  exact ⟨row_certificate hc (fun _ ha => ha) h.2.1,
    row_certificate hc (filter_subset _ _) h.2.2.1,h.2.2.2⟩

end RecordPacking.Short
