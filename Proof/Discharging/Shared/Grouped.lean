import ElevenCases
import DFlat.Cartwheel.Group
namespace DFlat.Structure
open Cartwheel Rules Rules.Wheel Plane

theorem grouped {n e f d : Nat} {G : Plane.Rotation n e f} {x : Fin (n+1)}
    (t : G.Triangulated) (hd : d=9 ∨ d=10) (dg : t.graph.degree x = d)
    (pos : 0 ≤ t.graph.finalCharge (phi t) x) (no : ¬found G (t.graph.Ball x 2)) :
    ∃ v : Nat → Fin (n+1), v 0 = x ∧ ((rim d).map v).Perm (t.graph.nb x) ∧
      (∀ p ∈ turns (rim d), Rules.Rotation.Turn G x (v p.1) (v p.2)) ∧
      ∃ a ∈ alphabet, ∃ b ∈ alphabet, ∃ c ∈ alphabet,
        (rim d).map (stamp t ∘ v) ∈ bucket d a b c := by
  obtain ⟨v,⟨r,p,s⟩,tail⟩ := representatives t hd dg (bounded_at t (by omega) no)
    (fun y _ => lemma7_2_bound t y x no) (neighbor_min t no) pos
  exact ⟨v,r,p,s,tail⟩

#print axioms grouped
end DFlat.Structure
