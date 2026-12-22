import DFlat.Plane.Insert
import DFlat.Plane.EdgeBound

namespace DFlat.Plane.Rotation
open Outside
variable {n e f : Nat} {G : Rotation n e f}

/-- A trace of diagonal insertions. Each step changes exactly two old
successors and appends the two new darts. -/
inductive Augments : {e f : Nat} → Rotation n e f → Nat →
    {m h : Nat} → Rotation n m h → Prop
  | done {e f : Nat} (G : Rotation n e f) : Augments G 0 G
  | add {e f m h k : Nat} {G : Rotation n e f} {a : Dart e}
      {M : Rotation n m h} (d : G.Diagonal a) (rest : Augments (inserted d) k M) :
      Augments G (k+1) M

theorem Augments.preserves {k m h} {M : Rotation n m h} (p : G.Augments k M) :
    e+k = m ∧ f+k = h ∧ ∀ x y, G.H x y → M.H x y := by
  induction p with
  | done => exact ⟨rfl,rfl,fun _ _ a => a⟩
  | add d _ ih =>
    exact ⟨by omega,by omega,fun x y ex => ih.2.2 x y ((inserted_adj d _ _).mpr (.inl ex))⟩

theorem Augments.coloring {k m h} {M : Rotation n m h} (p : G.Augments k M)
    {c} (hc : Coloring M.H c) : Coloring G.H c :=
  fun x y e => hc _ _ (p.preserves.2.2 x y e)

theorem triangulate (h : G.Simple) (s : G.Spherical) (ord : 4 ≤ n+1) :
    ∃ m f', ∃ M : Rotation n m f', M.Triangulated ∧ m = 3*(n+1)-6 ∧
      G.Augments (3*(n+1)-6-e) M := by
  have le := h.edge_bound s (by omega)
  suffices ∀ k e f, ∀ R : Rotation n e f, R.Simple → R.Spherical → e+k = 3*(n+1)-6 →
      ∃ m f', ∃ M : Rotation n m f', M.Triangulated ∧ m = 3*(n+1)-6 ∧ R.Augments k M from
    this (3*(n+1)-6-e) _ _ G h s (by omega)
  intro k
  induction k with
  | zero =>
    intro e f R hr sr size
    rcases hr.progress sr ord with t|⟨a,d⟩
    · exact ⟨_,_,R,t,t.size_exact,.done R⟩
    · have bad := (inserted_simple hr d).edge_bound (inserted_spherical sr d) (by omega)
      omega
  | succ k ih =>
    intro e f R hr sr size
    rcases hr.progress sr ord with t|⟨a,d⟩
    · have := t.size_exact
      omega
    · obtain ⟨m,g,M,t,sz,p⟩ :=
        ih _ _ _ (inserted_simple hr d) (inserted_spherical sr d) (by omega)
      exact ⟨m,g,M,t,sz,.add d p⟩

end DFlat.Plane.Rotation
