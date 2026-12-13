import GridPrice
namespace RecordPacking.Grid
open Finset Strips Short OMA.S_oeis_a397260 Inner Short.Fixed.Frontier

theorem bought {c P r p t T : ℕ} (hc : c ∈ Ico 2 11)
    (hp : 0 < p) (small : p < 1000) (hP : P/10^4=p)
    (cost : 100*t + cap100 c * 125 * 9^4 ≤ 100*T*9^5)
    (ok : check vec p t = true) : Cheap P r c T := by
  have b := (mem_Ico.mp hc).2
  have bb : B c = 1 := by rw [B,if_pos (by omega)]
  have lim : (p+1)*10^6 ≤ 10^16 := by omega
  have wide : ∀ q ∈ Ico 1 1000, Wide p 6 (len 6) q := fun _ hq => (enough hp hq).1
  have size := bins_le (p:=p) (L:=6) (Q:=1000) (len 6) lim (by decide)
  rw [filter_eq_self.mpr wide] at size
  have h1 := priced (r:=r) hp size
  have h2 : worth vec p (r%100) < t :=
    read_check (by omega) (fun a ha => (table a (mem_range.mpr ha)).1)
      (fun a ha i hi => (table a (mem_range.mpr ha)).2.1 i (mem_range.mpr hi)) ok
  have h3 := (fifteen_rows c (mem_Ico.mpr ⟨(mem_Ico.mp hc).1,by omega⟩)).2.2
  refine ⟨2,by decide,6,by decide,0,by decide,5,by decide,by decide,by decide,?_⟩
  change P/10^(6-2)=p at hP
  rw [hP,bb]
  refine ⟨lim,by decide,wide,?_⟩
  change 4*9^5*charge (Ico 1 1000) (upper p 6 (len 6)) (weights r) +
    (4*Short.top c+5*Short.full c)*1*9^5 < 4*9^5*(T*9^6)
  linarith only [cost,h1,h2,h3]

#print axioms bought
end RecordPacking.Grid
