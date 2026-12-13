import WidePack4
import WidePack28
import WidePack48
import WidePack64
import WidePack76
import WidePack87
import WidePack96
namespace RecordPacking.Thin
open Finset Matrix Simd Short Short.Fixed.Frontier OMA.S_oeis_a397260
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000

def allowed : List ℕ := [4,8,12,16,24,28,32,36,38,44,48,52,54,56,58,64,68,69,72,74,76,78,79,84,86,87,88,89,92,94,96,97,98,99]
def expanded (s : ℕ) : ℕ → ℕ :=
  (if s < 69 then (if s < 38 then (if s < 24 then (if s < 12 then (if s < 8 then expanded4 else expanded8) else (if s < 16 then expanded12 else expanded16)) else (if s < 32 then (if s < 28 then expanded24 else expanded28) else (if s < 36 then expanded32 else expanded36))) else (if s < 54 then (if s < 48 then (if s < 44 then expanded38 else expanded44) else (if s < 52 then expanded48 else expanded52)) else (if s < 58 then (if s < 56 then expanded54 else expanded56) else (if s < 64 then expanded58 else (if s < 68 then expanded64 else expanded68))))) else (if s < 87 then (if s < 78 then (if s < 74 then (if s < 72 then expanded69 else expanded72) else (if s < 76 then expanded74 else expanded76)) else (if s < 84 then (if s < 79 then expanded78 else expanded79) else (if s < 86 then expanded84 else expanded86))) else (if s < 94 then (if s < 89 then (if s < 88 then expanded87 else expanded88) else (if s < 92 then expanded89 else expanded92)) else (if s < 97 then (if s < 96 then expanded94 else expanded96) else (if s < 98 then expanded97 else (if s < 99 then expanded98 else expanded99))))))

theorem trusted {s k : ℕ} (hs : s ∈ allowed) (hk : k<10) :
    ∃ w, Simd.Safe (k*100+s) w ∧ (∀ i<1000, w i≤1024) ∧
      expanded s k = backwards w 1000 := by
  simp [allowed] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨last4 k,(safe4 k hk).1,(safe4 k hk).2,equal4 _ (mem_range.mpr hk)⟩
  · exact ⟨last8 k,(safe8 k hk).1,(safe8 k hk).2,equal8 _ (mem_range.mpr hk)⟩
  · exact ⟨last12 k,(safe12 k hk).1,(safe12 k hk).2,equal12 _ (mem_range.mpr hk)⟩
  · exact ⟨last16 k,(safe16 k hk).1,(safe16 k hk).2,equal16 _ (mem_range.mpr hk)⟩
  · exact ⟨last24 k,(safe24 k hk).1,(safe24 k hk).2,equal24 _ (mem_range.mpr hk)⟩
  · exact ⟨last28 k,(safe28 k hk).1,(safe28 k hk).2,equal28 _ (mem_range.mpr hk)⟩
  · exact ⟨last32 k,(safe32 k hk).1,(safe32 k hk).2,equal32 _ (mem_range.mpr hk)⟩
  · exact ⟨last36 k,(safe36 k hk).1,(safe36 k hk).2,equal36 _ (mem_range.mpr hk)⟩
  · exact ⟨last38 k,(safe38 k hk).1,(safe38 k hk).2,equal38 _ (mem_range.mpr hk)⟩
  · exact ⟨last44 k,(safe44 k hk).1,(safe44 k hk).2,equal44 _ (mem_range.mpr hk)⟩
  · exact ⟨last48 k,(safe48 k hk).1,(safe48 k hk).2,equal48 _ (mem_range.mpr hk)⟩
  · exact ⟨last52 k,(safe52 k hk).1,(safe52 k hk).2,equal52 _ (mem_range.mpr hk)⟩
  · exact ⟨last54 k,(safe54 k hk).1,(safe54 k hk).2,equal54 _ (mem_range.mpr hk)⟩
  · exact ⟨last56 k,(safe56 k hk).1,(safe56 k hk).2,equal56 _ (mem_range.mpr hk)⟩
  · exact ⟨last58 k,(safe58 k hk).1,(safe58 k hk).2,equal58 _ (mem_range.mpr hk)⟩
  · exact ⟨last64 k,(safe64 k hk).1,(safe64 k hk).2,equal64 _ (mem_range.mpr hk)⟩
  · exact ⟨last68 k,(safe68 k hk).1,(safe68 k hk).2,equal68 _ (mem_range.mpr hk)⟩
  · exact ⟨last69 k,(safe69 k hk).1,(safe69 k hk).2,equal69 _ (mem_range.mpr hk)⟩
  · exact ⟨last72 k,(safe72 k hk).1,(safe72 k hk).2,equal72 _ (mem_range.mpr hk)⟩
  · exact ⟨last74 k,(safe74 k hk).1,(safe74 k hk).2,equal74 _ (mem_range.mpr hk)⟩
  · exact ⟨last76 k,(safe76 k hk).1,(safe76 k hk).2,equal76 _ (mem_range.mpr hk)⟩
  · exact ⟨last78 k,(safe78 k hk).1,(safe78 k hk).2,equal78 _ (mem_range.mpr hk)⟩
  · exact ⟨last79 k,(safe79 k hk).1,(safe79 k hk).2,equal79 _ (mem_range.mpr hk)⟩
  · exact ⟨last84 k,(safe84 k hk).1,(safe84 k hk).2,equal84 _ (mem_range.mpr hk)⟩
  · exact ⟨last86 k,(safe86 k hk).1,(safe86 k hk).2,equal86 _ (mem_range.mpr hk)⟩
  · exact ⟨last87 k,(safe87 k hk).1,(safe87 k hk).2,equal87 _ (mem_range.mpr hk)⟩
  · exact ⟨last88 k,(safe88 k hk).1,(safe88 k hk).2,equal88 _ (mem_range.mpr hk)⟩
  · exact ⟨last89 k,(safe89 k hk).1,(safe89 k hk).2,equal89 _ (mem_range.mpr hk)⟩
  · exact ⟨last92 k,(safe92 k hk).1,(safe92 k hk).2,equal92 _ (mem_range.mpr hk)⟩
  · exact ⟨last94 k,(safe94 k hk).1,(safe94 k hk).2,equal94 _ (mem_range.mpr hk)⟩
  · exact ⟨last96 k,(safe96 k hk).1,(safe96 k hk).2,equal96 _ (mem_range.mpr hk)⟩
  · exact ⟨last97 k,(safe97 k hk).1,(safe97 k hk).2,equal97 _ (mem_range.mpr hk)⟩
  · exact ⟨last98 k,(safe98 k hk).1,(safe98 k hk).2,equal98 _ (mem_range.mpr hk)⟩
  · exact ⟨last99 k,(safe99 k hk).1,(safe99 k hk).2,equal99 _ (mem_range.mpr hk)⟩

noncomputable def fine (c p d j r : ℕ) :=
  dot (headCost c p d j) (expanded (r%100) (r/100))

theorem fine_bound {c p d j z l m : ℕ} (hc : c ∈ Ico 2 17)
    (hm : 200000000≤m) (hu : m<c*10^(z+8+l)) (hp : p=m/10^(l+3+d))
    (hs : p<16000000) (hd : d≤6) (hj : j≤2)
    (code : m%100 ∈ allowed)
    (ok : fine c p d j (m%1000) < enough c (standard c) z j) :
    A m < standard c*9^(z+6+l) := by
  have bj : B c*10^j ≤ 200 := by
    have v : j=0 ∨ j=1 ∨ j=2 := by omega
    unfold B
    rcases v with rfl|rfl|rfl <;> split <;> decide
  obtain ⟨w,h,b,e⟩ := trusted code (by omega : m%1000/100<10)
  rw [show m%1000/100*100+m%100=m%1000 by omega] at h
  rw [fine,show m%1000%100=m%100 by omega,e] at ok
  exact balance hc (by omega) hu hj (small_three hp hm hs hd (by omega) h b ok)

#print axioms trusted
#print axioms fine_bound
end RecordPacking.Thin