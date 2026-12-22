import DFlat.Structure.Bounds
import DFlat.Outside

/-! Number the spokes of the free completion by (interior, ring position).
Two successive spokes border a triangle. When its shared vertex is on
the ring, the triangle disappears entirely on deletion. Otherwise we
record the edge opposite the interior vertex. -/
namespace DFlat.Structure
open Trace Outside

abbrev Spoke := Nat × Nat

def joins (g : Patch) (x : Spoke) : Prop :=
  Internal g x.1 ∧ x.2 < g.ring ∧ adjacent g x.1 x.2

def sides (x : Spoke) : List Spoke → List (Nat × Nat)
  | [] => []
  | y::ys => if x.2 = y.2 then sides y ys else (x.2,y.2) :: sides y ys

def consecutive (g : Patch) (x : Spoke) : List Spoke → Prop
  | [] => True
  | y::ys => (if x.2 = y.2 then adjacent g x.1 y.1 else
              x.1 = y.1 ∧ adjacent g x.2 y.2) ∧ consecutive g y ys

structure Belt (g : Patch) (s : Spoke) (l : List Spoke) : Prop where
  positive : 0 < g.ring
  linked : ∀ x ∈ l ++ [s], joins g x
  distinct : (l ++ [s]).Nodup
  turns : consecutive g s (l ++ [s])
  boundary : sides s (l ++ [s]) = chain 0 (List.range' 1 (g.ring-1)) 0

end DFlat.Structure
