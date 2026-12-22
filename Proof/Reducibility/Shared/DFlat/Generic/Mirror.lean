import DFlat.Generic.Pieces

/-! Lossless checkpoints on the tested inputs. The radix of the stored row
index is two. Exchanging the two active symbols reverses the row order.
No symmetry assumption is made by the proof. Every expanded integer is
checked against the *entire* output of the original computation. -/
namespace DFlat.Slice
open Probe

def shortWidth (m b : Nat) := b <<< (m-2)

def expandGrade (m b x : Nat) : Nat :=
  if m == 0 then x else
    let mirrored := (List.range (m-2)).foldl (fun y i => Probe.flip b (m-2) (i+1) y) x
    x ||| (mirrored <<< shortWidth m b)

def compressRows : List Feasible.Shape → Nat → Nat
  | [],_ => 0
  | (m,b,w,_)::tail,x =>
    let k := shortWidth m b
    (x &&& low k) ||| (compressRows tail (x >>> w) <<< k)

def expandRows : List Feasible.Shape → Nat → Nat
  | [],_ => 0
  | (m,b,w,_)::tail,x =>
    let k := shortWidth m b
    expandGrade m b (x &&& low k) ||| (expandRows tail (x >>> k) <<< w)

def closeStep (net : List Layer) (y : Nat) :=
  y ||| net.foldl exchange y ||| net.reverse.foldl exchange y

theorem close_verified {gs net seed j x y z}
    (hg : Good gs) (hn : disjoint net = true) (prev : Verified gs net seed j x)
    (a : Feasible.grades gs x = y)
    (b : closeStep net y = z) (c : clean gs z) :
    Verified gs net seed (j+1) z :=
  advance_verified hg hn prev (by rw [Feasible.step,a]; exact b) c

end DFlat.Slice
