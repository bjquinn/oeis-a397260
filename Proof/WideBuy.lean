import WideLaw

namespace RecordPacking.Uniform
open Finset Strips Short OMA.S_oeis_a397260 Inner Short.Fixed.Frontier
open Grid (vec)

theorem bought {c P r p t T : ℕ} (hc : c ∈ Ico 2 11)
    (hp : 0 < p) (small : p < 1000) (hP : P/10^4=p)
    (cost : 100*t + cap100 c * 125 * 9^4 ≤ 100*T*9^5)
    (h2 : Grid.worth vec p (r%100) < t) : Cheap P r c T := by
  have b := (mem_Ico.mp hc).2
  have bb : B c = 1 := by rw [B,if_pos (by omega)]
  have lim : (p+1)*10^6 ≤ 10^16 := by omega
  have wide : ∀ q ∈ Ico 1 1000, Wide p 6 (len 6) q := fun _ hq => (Grid.enough hp hq).1
  have size := bins_le (p:=p) (L:=6) (Q:=1000) (len 6) lim (by decide)
  rw [filter_eq_self.mpr wide] at size
  have h1 := Grid.priced (r:=r) hp size
  have h3 := (fifteen_rows c (mem_Ico.mpr ⟨(mem_Ico.mp hc).1,by omega⟩)).2.2
  refine ⟨2,by decide,6,by decide,0,by decide,5,by decide,by decide,by decide,?_⟩
  change P/10^(6-2)=p at hP
  rw [hP,bb]
  refine ⟨lim,by decide,wide,?_⟩
  change 4*9^5*charge (Ico 1 1000) (upper p 6 (len 6)) (weights r) +
    (4*Short.top c+5*Short.full c)*1*9^5 < 4*9^5*(T*9^6)
  linarith only [cost,h1,h2,h3]

theorem deep {a c P r p t T : ℕ} (hc : c ∈ Ico 2 11)
    (hp : 0 < p) (small : p < 10000000) (hP : P/10^(6-a)=p) (ha : 2 ≤ a) (ha' : a ≤ 6)
    (cost : 100*t + cap100 c * 125 * 9^4 ≤ 100*T*9^5)
    (h2 : bill p (r%100) < t * 9^(a-2)) : Cheap P r c T := by
  have b := (mem_Ico.mp hc).2
  have bb : B c = 1 := by rw [B,if_pos (by omega)]
  have lim : (p+1)*10^6 ≤ 10^16 := by omega
  have wide : ∀ q ∈ Ico 1 1000, Wide p 6 (len 6) q := fun _ hq => (enough hp hq).1
  have size := bins_le (p:=p) (L:=6) (Q:=1000) (len 6) lim (by decide)
  rw [filter_eq_self.mpr wide] at size
  have h1 := priced (r:=r) hp size
  have h3 := (fifteen_rows c (mem_Ico.mpr ⟨(mem_Ico.mp hc).1,by omega⟩)).2.2
  refine ⟨a,ha',6,by omega,0,by decide,a+3,by omega,by omega,by omega,?_⟩
  rw [hP,bb]
  refine ⟨lim,by decide,wide,?_⟩
  change 4*9^5*charge (Ico 1 1000) (upper p 6 (len 6)) (weights r) +
    (4*Short.top c+5*Short.full c)*1*9^(a+3) < 4*9^5*(T*9^(6+a-2))
  rw [show a+3=5+(a-2) by omega,show 6+a-2=6+(a-2) by omega,pow_add 9 5,pow_add 9 6]
  have u := Nat.mul_le_mul_right (9^(a-2)) cost
  have v := Nat.mul_le_mul_right (9^(a-2)) h3
  linarith only [u,h1,h2,v]

theorem good {c P p t T : ℕ} (r : ℕ) (hc : c ∈ Ico 2 11)
    (hp : 0 < p) (small : p < 1000) (hP : P/10^4=p)
    (cost : 100*t + cap100 c * 125 * 9^4 ≤ 100*T*9^5)
    (pass : Passed p t) : Cheap P r c T := by
  obtain ⟨z,hz⟩ := pass
  rw [acceptable,Bool.and_eq_true] at hz
  have hr : r%100<100 := by omega
  have k := List.all_eq_true.mp hz.2 _ (List.mem_range.mpr hr)
  rw [Bool.or_eq_true,decide_eq_true_eq] at k
  rcases k with flag|f
  · exact bought hc hp small hP cost (Grid.read_flag hr flag hz.1)
  let i := P/1000%10
  let j := P/100%10
  have ei : P/1000=10*p+i := by unfold i; omega
  have ej : P/100=(10*p+i)*10+j := by unfold j; omega
  have u := List.all_eq_true.mp f i (List.mem_range.mpr (by unfold i; omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at u
  rcases u with h|h
  · exact deep (a:=3) hc (by omega) (by omega) ei (by decide) (by decide) cost h
  have v := of_decide_eq_true (List.all_eq_true.mp h j (List.mem_range.mpr (by unfold j; omega)))
  exact deep (a:=4) hc (by omega) (by omega) ej (by decide) (by decide) cost v

#print axioms good
end RecordPacking.Uniform
