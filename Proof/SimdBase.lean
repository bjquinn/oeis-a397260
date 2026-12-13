import WindowLaw
namespace RecordPacking.Simd
def base : ℕ := 2^88
def ones : Nat := ((1 <<< 88000)-1)/((1 <<< 88)-1)
def flag : Nat := (1 <<< 87)*ones
def index : Nat := (999*(1 <<< 88000) - (ones-1))/((1 <<< 88)-1)
def ge (x y : Nat) :=
  let z := (flag+x-y) &&& flag
  z - (z >>> 87)
def pick (x y : Nat) := x ^^^ ((x ^^^ y) &&& ge y x)

def take (x y v : ℕ) := v &&& ge x y
def peel (q p r a k : ℕ) := (r - take r (k*q) (k*q), a + take r (k*q) (k*p))

def digit (q p r : ℕ) :=
  let u := peel q p r 0 8
  let v := peel q p u.1 u.2 4
  let w := peel q p v.1 v.2 2
  peel q p w.1 w.2 1

def step (top unit rem p best j : Nat) : Nat × Nat × Nat :=
  let q := 10^j * unit
  let s := digit q p rem
  let t1 := s.1
  let v := s.2
  let prior := v - (p &&& ge v p) + (ones &&& ge q ((top/2+1)*ones))
  let candidate := 9^j * (prior &&& ge (999998*ones) t1)
  (t1, v + (ones &&& ge q ((top+1)*ones)), pick candidate best)

def solve (top unit : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, p, best => pick p best
  | j+1, t, p, best =>
    let y := step top unit t p best j
    solve top unit j y.1 y.2.1 y.2.2

def costs (P a : Nat) :=
  let top := (P+1)*1000000-1
  solve top (a*1000*ones+index) 14 (top*ones) ones 0
def blocks (P a : Nat) : Nat → Nat
  | 0 => costs P a
  | j+1 => blocks P a j + blocks P (a+2^j) j

def dot (x w : Nat) := ((x*w) >>> 87912) % (1 <<< 88)
#print axioms digit
#print axioms step
end RecordPacking.Simd
