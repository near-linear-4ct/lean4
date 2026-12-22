import Advance
namespace Probe

-- One bit per base-three assignment of frontier edges. A local relation
-- consumes the most significant trits, then emits new trits in their place.
def replicate3 (s : Nat) : Nat → Nat → Nat
  | 0, z => z
  | i+1,z =>
    let x := replicate3 s i z
    let w := s * 3^i
    x ||| (x <<< w) ||| (x <<< (w+w))

def tritMask (n i v : Nat) : Nat :=
  let s := 3^i
  replicate3 (3*s) (n-i-1) (low s <<< (v*s))

def transpose3 (n x i j : Nat) : Nat :=
  let w := 3^j - 3^i
  let m := (tritMask n i 1 &&& tritMask n j 0) ||| (tritMask n i 2 &&& tritMask n j 1)
  let m' := tritMask n i 2 &&& tritMask n j 0
  exchange (exchange x (w,m)) (2*w,m')

abbrev Move := Nat × Nat
abbrev Action := Nat × Nat × List Move × List Move
def triangleStep (x : Nat) (a : Action) : Nat :=
  let (n,k,swaps,arcs) := a
  let t := swaps.foldl (fun z s => transpose3 n z s.1 s.2) x
  let w := 3^(n-k)
  if arcs.isEmpty then t else
    arcs.foldl (fun acc e => acc ||| (((t >>> (w*e.1)) &&& low w) <<< (w*e.2))) 0

def initial (acts : List Action) (net : List Layer) : Nat :=
  net.foldl exchange (acts.foldl triangleStep 1)

end Probe
