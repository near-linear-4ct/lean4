import TenStamp
import DFlat.Cartwheel.NineFan

namespace DFlat.Cartwheel
open Plane Rules Rules.Rotation Rules.Wheel Structure

def Safe (word : List Nat) (cs : List (List Nat)) : Prop :=
  ∀ {n e f : Nat} {G : Plane.Rotation n e f} (t : G.Triangulated)
    {x : Fin (n+1)} {F : Nat → Fin (n+1)},
    t.graph.degree x = word.length → F 0 = x →
    (rim word.length).map (stamp t ∘ F) = word →
    (∀ p ∈ Fan.triangles word, Turn G (F p.1) (F p.2.1) (F p.2.2)) →
    ¬ found G (t.graph.Ball x 2) →
    ∀ clause ∈ cs, ¬∀ q ∈ clause, max 5 (stamp t (F (q/10))) = q%10

/-- Decode a family of disjunctive exclusions. Base 512 digits store
10·label + degree or a zero marking the beginning of a new clause.
The count is the number of digits. -/
def unpack : Nat → Nat → List (List Nat)
  | 0, _ => []
  | n+1, z =>
    let tail := unpack n (z/512)
    if z%512 = 0 then []::tail
    else match tail with
      | [] => [[z%512]]
      | l::ls => (z%512 :: l) :: ls

end DFlat.Cartwheel
