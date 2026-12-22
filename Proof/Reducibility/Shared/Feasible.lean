import Advance

/- The live table always represents feasible assignments. There is no
   complement operation. Padding is zero, so saturation means equality
   with a mask containing ones exactly in the active lanes. -/
namespace Probe.Feasible
set_option autoImplicit false

def replicateBits (b lanes : Nat) : Nat → Nat
  | 0 => low lanes
  | n+1 =>
    let v := replicateBits b lanes n
    v ||| (v <<< (b <<< n))

abbrev Shape := Nat × Nat × Nat × Nat
-- Pair alternatives are universal (AND), selecting a flip is existential
-- (OR). A saturated child does not constrain the intersection.
def walk (b lanes : Nat) : Nat → Nat → Work → Nat → Nat
  | 0, _, _, x => x
  | _+1, _, [], x => x
  | fuel+1, d, (i,k)::tail, x =>
    if x == replicateBits b lanes d then x else
    if fuel == 0 then
      let other := (List.range k).foldl (fun acc a => acc &&& flip b d (i - (2*a+1)) x) (low (b <<< d))
      x ||| flip b d i other
    else
    let h := b <<< (d-1)
    let z := top b d i x
    let a := z &&& low h
    let c := z >>> h
    let y := (List.range k).foldl (fun acc t =>
      let j := i - (2*t+1)
      let todo := push (i-1) t (push (j-1) (k-1-t) tail)
      let child := walk b lanes fuel (d-1) todo (a ||| flip b (d-1) j c)
      if child == replicateBits b lanes (d-1) then acc else
      acc &&& (child ||| (flip b (d-1) j child <<< h))) (replicateBits b lanes d)
    top b d i y

-- The last pair is redundant by color symmetry. There is no depth cap.
def grades : List Shape → Nat → Nat
  | [],_ => 0
  | (m,b,w,lanes)::gs,x =>
    let v := if m == 0 then x &&& low lanes else
      walk b lanes (m/2-1) (m-1) [(m-1,m/2)] (x &&& low (b <<< (m-1)))
    v ||| (grades gs (x >>> w) <<< w)

def step (gs : List Shape) (net : List Layer) (x : Nat) : Nat :=
  let y := grades gs x
  y ||| net.foldl exchange y ||| net.reverse.foldl exchange y
end Probe.Feasible
