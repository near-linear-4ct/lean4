import Transfer

namespace Probe
set_option autoImplicit false

-- A grade has m active endpoints, b padded binary lanes per row, and
-- w storage bits including any final padding to the next word.
abbrev Grade := Nat × Nat × Nat

def allGrades : List Grade → Nat → Nat
  | [], _ => 0
  | (m,b,w)::gs, x =>
    let v := if m == 0 then x &&& 1 else step true m b (x &&& low (b <<< (m-1)))
    v ||| (allGrades gs (x >>> w) <<< w)

abbrev Layer := Nat × Nat

def exchange (x : Nat) (layer : Layer) : Nat :=
  let t := (x ^^^ (x >>> layer.1)) &&& layer.2
  (x ^^^ t) ^^^ (t <<< layer.1)

-- K(X) is invariant under 2 <-> 3. Union with the two other cyclic
-- renamings covers all six permutations. Reverse switches give the inverse.
def advance (gs : List Grade) (net : List Layer) (x : Nat) : Nat :=
  let y := allGrades gs x
  y ||| net.foldl exchange y ||| net.reverse.foldl exchange y

def iterate (gs : List Grade) (net : List Layer) : Nat → Nat → Nat
  | 0,x => x
  | t+1,x => advance gs net (iterate gs net t x)
end Probe
