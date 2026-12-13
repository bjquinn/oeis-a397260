import ThinCover
namespace RecordPacking.Thin

def dilate (v : ℕ) : ℕ → ℕ
  | 0 => v
  | n+1 =>
    let x := dilate v n
    let g := 2^(9-n)
    let mask := (((1:ℕ) <<< (10*g))-1)*(((1:ℕ) <<< 90112)-1)/(((1:ℕ) <<< (88*g))-1)
    (x ||| (x <<< (78*g))) &&& mask

#print axioms dilate
end RecordPacking.Thin