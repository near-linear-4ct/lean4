import DFlat.Structure.Angles
import DFlat.Plane.CycleSides

namespace DFlat.Plane.Rotation
variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}

def Sides.occupied (s : G.Sides ds) (q : Bool) : Prop :=
  ∃ x, G.off ds x ∧ s.side x = q ∧
    (ds.length = 5 → ∃ y, G.off ds y ∧ s.side y = q ∧ y ≠ x)

/-- Both sides are measured in G. A side of a five-cycle must
contain at least two different vertices. -/
def Obstructing (G : Rotation n e f) (ds : List (Dart e)) : Prop :=
  G.Cycle ds ∧ ds.length ≤ 5 ∧ ∃ s : G.Sides ds, s.Exact ∧ ∀ q, s.occupied q

end DFlat.Plane.Rotation

namespace DFlat.Structure
open Plane Plane.Rotation
variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}
    {x y z : Fin (n+1)} {d : Dart e} {q : Bool}

private theorem reverse_adj (h : G.H x y) : G.H y x := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact ⟨rev a,rfl,by simp⟩

private theorem opposite_adj (t : G.Triangulated) (d : Dart e) :
    G.H (G.tail d) (G.opposite d) ∧ G.H (G.head d) (G.opposite d) := by
  constructor
  · apply reverse_adj
    refine ⟨G.step (G.step d),G.follows _,?_⟩
    rw [← G.follows,t.tri]
  · exact ⟨G.step d,G.follows _,rfl⟩

private theorem no_loop (t : G.Triangulated) (x) : ¬ G.H x x := by
  rintro ⟨a,b,h⟩
  exact t.noLoop a (b.trans h.symm)

def AtEdge (G : Rotation n e f) (x y z : Fin (n+1)) :=
  z ≠ x ∧ z ≠ y ∧ G.H x z ∧ G.H y z ∧ G.H z x ∧ G.H z y

theorem at_edge (t : G.Triangulated) (q : Bool) (hx : G.tail d = x) (hy : G.head d = y) :
    AtEdge G x y (flank G q d) := by
  subst x y
  have edges : G.H (G.tail d) (flank G q d) ∧ G.H (G.head d) (flank G q d) := by
    cases q
    · have h := opposite_adj t (rev d)
      rw [show G.head (rev d) = G.tail d by simp [head]] at h
      exact h.symm
    · exact opposite_adj t d
  exact ⟨fun h => no_loop t _ (h ▸ edges.1),fun h => no_loop t _ (h ▸ edges.2),
    edges.1,edges.2,reverse_adj edges.1,reverse_adj edges.2⟩

def OnSide (s : G.Sides ds) (q : Bool) (x : Fin (n+1)) := G.off ds x ∧ s.side x = q

theorem onSide_of (s : G.Sides ds) (q : Bool) (hd : d ∈ ds)
    (out : G.off ds (flank G q d)) : OnSide s q (flank G q d) := by
  cases q
  · exact ⟨out,s.right _ hd out⟩
  · exact ⟨out,s.left _ hd out⟩

theorem occupied_four {s : G.Sides ds} {w : Fin (n+1)}
    (a : OnSide s q x) (b : OnSide s q y) (c : OnSide s q z) (h : OnSide s q w)
    (diff : y = x → z = x → w = x → False) : s.occupied q := by
  refine ⟨x,a.1,a.2,fun _ => ?_⟩
  by_cases p : y = x
  · by_cases r : z = x
    · exact ⟨w,h.1,h.2,diff p r⟩
    · exact ⟨z,c.1,c.2,r⟩
  · exact ⟨y,b.1,b.2,p⟩

end DFlat.Structure
