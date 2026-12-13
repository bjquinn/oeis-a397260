namespace RecordPacking.EvalRows

def digit : Nat → Nat → Nat
  | 0, _ => 1
  | s+1, y => digit s (y/10) * (y%10)

def highest (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => max (highest f k) (f k)

def vec (f : Nat → Nat) : Array Nat :=
  Array.ofFn (n:=100) fun i => f i.val

def entry (a : Array Nat) (i : Nat) := a[i]?.getD 0
def line (a : Array (Array Nat)) (i : Nat) := a[i]?.getD #[]

def weights (r : Nat) := vec fun q =>
  highest (fun y => if q*y%100=r%100 then digit 2 y else 0) 100

def update (lo back w : Array Nat) (i : Nat) :=
  let cost := digit 4 i
  vec fun h => max (entry lo h) (entry back ((h+1)%100) + cost * entry w h)

def build (g : Nat) (w : Array Nat) : Nat → Array (Array Nat)
  | 0 => #[#[]]
  | i+1 =>
    let a := build g w i
    a.push (update (line a i) (line a (i+1-g)) w i)

def best (w : Array Nat) (a : Nat) :=
  let last := line (build (a*a/10) w 10000) 10000
  highest (entry last) 100

def subtotal (w : Array Nat) : Nat → Nat
  | 0 => 0
  | k+1 => subtotal w k + digit 2 (10+k) * best w (10+k)

def price (r : Nat) := subtotal (weights r) 90

end RecordPacking.EvalRows
