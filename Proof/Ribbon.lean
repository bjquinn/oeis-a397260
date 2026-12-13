namespace RecordPacking.Ribbon

def base : Nat := 2^28
def span : Nat := 2^560
def ones : Nat := (span-1)/(base-1)
def flag : Nat := 2^27 * ones
def weight (r : Nat) : Nat :=
  if r%20=18 then 0x100000009000002400000000000000000003f0000030000000000000480000000000001000000000000024000001b000000000000000000030000005100000480000000 else
    0x1200000360000020000004800000000000012000003600000510000040000000000000120000036000002000000480000000000003f0000036000002400000400000000

def rot (x : Nat) : Nat := x / base + x % base * 2^532

def choose (x y : Nat) : Nat :=
  let bits := (flag + y - x) &&& flag
  let mask := bits - bits / 2^27
  x ^^^ ((x ^^^ y) &&& mask)

def product (i : Nat) : Nat := i%10 * (i/10%10) * (i/100%10)

def shift (g : Nat) := 2^(560*(g-1))
def next (w g z i : Nat) : Nat :=
  let lo := z % span
  let back := z / shift g
  let take := rot back + product i * w
  (z % shift g) * span + choose lo take

def run (w g : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => next w g (run w g i) i

def result (r g : Nat) := run (weight r) g 1000 % span

def test (r g m : Nat) : Bool :=
  ((result r g + (2^27-1-m)*ones) &&& flag) == 0

end RecordPacking.Ribbon
