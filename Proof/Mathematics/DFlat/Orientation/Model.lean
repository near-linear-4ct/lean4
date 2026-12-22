import DFlat.Structure.Angles
import DFlat.Rules.Reconcile

/-!
The source orientation is the cyclic order of the completed star at
every internal vertex. This specifies all triangular faces incident with
that vertex, including the faces which do not touch the ring.
-/
namespace DFlat.Orientation
open Plane Structure Trace

abbrev Rows := List (List Nat)

def row (g : Patch) (rs : Rows) (x : Nat) : List Nat := (rs[x-g.ring]?).getD []

structure Order (g : Patch) (rs : Rows) : Prop where
  nodup : ∀ i, Internal g i → (row g rs i).Nodup
  adj : ∀ i, Internal g i → ∀ j, j ∈ row g rs i ↔ adjacent g i j
  tri : ∀ i, Internal g i → ∀ p ∈ Rules.turns (row g rs i), adjacent g p.1 p.2

def oriented {n e f : Nat} (g : Patch) (rs : Rows)
    (G : Rotation n e f) (v : Nat → Fin (n+1)) : Prop :=
  ∀ i, Internal g i → ∀ p ∈ Rules.turns (row g rs i),
    G.Triangle (v i) (v p.1) (v p.2)

/-- Low digits first. Zero ends the row, other digits store one plus a
zero-based vertex label. -/
def decode : Nat → Nat → Rows
  | 0,_ => []
  | n+1,z =>
    let rest := decode n (z/64)
    if z%64 = 0 then []::rest
    else match rest with
    | [] => [[z%64-1]]
    | l::ls => ((z%64-1)::l)::ls

end DFlat.Orientation
