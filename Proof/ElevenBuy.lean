import ElevenLaw
namespace RecordPacking.Eleven
open Finset Strips Short OMA.S_oeis_a397260 Inner Short.Fixed.Frontier

theorem buy2 {c P r p t T : ℕ} (hc : c ∈ Ico 11 17)
    (hp : 2 ≤ p) (small : p < 100000) (hP : P/10^4=p)
    (cost : 100*t*16 + cap100 c * 125 * 9^4 ≤ 100*T*9^5)
    (pass : check p t = true) : Cheap P r c T := by
  have h2 := read_check (r:=r%100) (by omega) pass
  have b := (mem_Ico.mp hc).1
  have k := (mem_Ico.mp hc).2
  have bb : B c = 2 := by rw [B,if_neg (by omega)]
  have lim : (p+1)*10^6 ≤ 10^16 := by omega
  have wide : ∀ q ∈ Ico 1 2000, Wide p 6 (len 6) q := fun _ hq => (enough hp hq).1
  have size := bins_le (p:=p) (L:=6) (Q:=2000) (len 6) lim (by decide)
  rw [filter_eq_self.mpr wide] at size
  have h1 := priced (r:=r) hp size
  have h3 := (fifteen_rows c (mem_Ico.mpr ⟨by omega,by omega⟩)).2.2
  refine ⟨2,by decide,6,by decide,0,by decide,5,by decide,by decide,by decide,?_⟩
  change P/10^(6-2)=p at hP
  rw [hP,bb]
  refine ⟨lim,by decide,wide,?_⟩
  change 4*9^5*charge (Ico 1 2000) (upper p 6 (len 6)) (weights r) +
    (4*Short.top c+5*Short.full c)*1*9^5 < 4*9^5*(T*9^6)
  linarith only [cost,h1,h2,h3]



theorem buy3 {c P r p t T : ℕ} (hc : c ∈ Ico 11 17)
    (hp : 2 ≤ p) (small : p < 100000) (hP : P/10^3=p)
    (cost : 100*t*16 + cap100 c * 125 * 9^5 ≤ 100*T*9^6)
    (pass : check p t = true) : Cheap P r c T := by
  have h2 := read_check (r:=r%100) (by omega) pass
  have b := (mem_Ico.mp hc).1
  have k := (mem_Ico.mp hc).2
  have bb : B c = 2 := by rw [B,if_neg (by omega)]
  have lim : (p+1)*10^6 ≤ 10^16 := by omega
  have wide : ∀ q ∈ Ico 1 2000, Wide p 6 (len 6) q := fun _ hq => (enough hp hq).1
  have size := bins_le (p:=p) (L:=6) (Q:=2000) (len 6) lim (by decide)
  rw [filter_eq_self.mpr wide] at size
  have h1 := priced (r:=r) hp size
  have h3 := (fifteen_rows c (mem_Ico.mpr ⟨by omega,by omega⟩)).2.2
  refine ⟨3,by decide,6,by decide,0,by decide,6,by decide,by decide,by decide,?_⟩
  change P/10^(6-3)=p at hP
  rw [hP,bb]
  refine ⟨lim,by decide,wide,?_⟩
  change 4*9^5*charge (Ico 1 2000) (upper p 6 (len 6)) (weights r) +
    (4*Short.top c+5*Short.full c)*1*9^6 < 4*9^5*(T*9^7)
  linarith only [cost,h1,h2,h3]




theorem cleared {P r i : ℕ} (h : slot i = true) (eq : P/10000=1000+i) (hi : i<100) :
    Cheap P r 11 1017 := by
  unfold slot at h
  split at h
  next he =>
    subst i
    let k := P/1000%10
    have e : P/1000 = 10790+k := by unfold k; omega
    have u := List.all_eq_true.mp h k (List.mem_range.mpr (by unfold k; omega))
    exact buy3 (t:=18791421) (by decide) (by omega) (by omega) e (by decide) u
  next =>
    exact buy2 (t:=2087935) (by decide) (by omega) (by omega) eq (by decide) h

#print axioms cleared
end RecordPacking.Eleven
