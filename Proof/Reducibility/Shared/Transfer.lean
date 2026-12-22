/- Benchmark of one fixed-color Kempe step. No global correctness theorem.
   Lane-major batches: the least significant endpoint (0) is implicit by
   parity. Pair (i,j) toggles axes i,j, with i>j. Rank i has stride B*2^(i-1).
   pending holds nonempty (largest index, number of pairs) intervals.
   Higher axes of closed pairs may contain data but are never flipped again. -/
namespace Probe
set_option autoImplicit false
def low (n : Nat) : Nat := (1 <<< n) - 1

-- Mask for the low half of each period. No division of large numbers.
def repeatRows (w : Nat) : Nat → Nat
  | 0 => low w
  | k+1 => let v := repeatRows w k
           v ||| (v <<< (w <<< (k+1)))

def flip (b d i x : Nat) : Nat :=
  if i == 0 then x else
    let stride := b <<< (i-1)
    let mask := repeatRows stride (d-i)
    ((x &&& mask) <<< stride) ||| ((x >>> stride) &&& mask)

-- Exchange axis i with the highest axis d, preserving other dimensions.
def top (b d i x : Nat) : Nat :=
  if i == d then x else
    let stride := b <<< (i-1)
    let half := b <<< (d-1)
    let dist := half - stride
    let mask := repeatRows stride (d-1-i) <<< stride
    let delta := (x ^^^ (x >>> dist)) &&& mask
    (x ^^^ delta) ^^^ (delta <<< dist)

abbrev Work := List (Nat × Nat)
def push (i k : Nat) (tail : Work) : Work :=
  if k == 0 then tail else (i,k)::tail

def walk (half : Bool) (b : Nat) : Nat → Nat → Work → Nat → Nat
  | 0, _, _, x => x
  | _+1, _, [], x => x
  | fuel+1, d, (i, k)::tail, x =>
    let h := b <<< (d-1)
    let z := if half then top b d i x else x
    let ax := if half then z &&& low h else z
    let bx := if half then z >>> h else flip b d i z
    let y := (List.range k).foldl (fun acc a =>
      let j := i - (2*a+1)
      let todo := push (i-1) a (push (j-1) (k-1-a) tail)
      if half then
        let child := walk half b fuel (d-1) todo (ax ||| flip b (d-1) j bx)
        acc &&& (child ||| (flip b (d-1) j child <<< h))
      else
        acc &&& walk half b fuel d todo (ax ||| flip b d j bx))
      (low (b <<< d))
    if half then top b d i y else y

def step (half : Bool) (m b x : Nat) : Nat :=
  walk half b (m/2) (m-1) [(m-1,m/2)] x
end Probe
