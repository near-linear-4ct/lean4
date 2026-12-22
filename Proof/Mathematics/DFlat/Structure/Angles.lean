import DFlat.Plane.Circuit
import DFlat.Plane.Placement
import DFlat.Structure.Path
import DFlat.Charge.FromRotation

/-! The local argument for Lemma 3.1. The map v is defined on completion
positions, with no global injectivity on its ring. A chord can identify
a ring position with an interior vertex. Local injectivity at an interior
vertex is enough to identify a *label* along a fan of triangles. -/
namespace DFlat.Structure
open Plane Plane.Rotation
variable {n e f : Nat} {G : Rotation n e f} {g : Trace.Patch}
    {v : Nat → Fin (n+1)} {i j u a b c w : Nat}

def Common (g : Trace.Patch) (v : Nat → Fin (n+1)) (i j : Nat) (z : Fin (n+1)) :=
  ∃ k, k < g.ring+g.inner ∧ adjacent g i k ∧ adjacent g j k ∧ v k = z

/-- Local properties of the free completion used before inducedness has
been established. Faces on *both* sides of an internal edge lift. -/
structure Stars (g : Trace.Patch) (G : Rotation n e f) (v : Nat → Fin (n+1)) : Prop where
  localInj : ∀ i j k, Internal g i → adjacent g i j → adjacent g i k → v j = v k → j = k
  lift : ∀ i j, Internal g i → Internal g j → adjacent g i j →
    ∀ d, G.tail d = v i → G.head d = v j → Common g v i j (G.opposite d)

def flank (G : Rotation n e f) (side : Bool) (d : Dart e) :=
  G.opposite (if side then d else rev d)

theorem Stars.side (s : Stars g G v) (hi : Internal g i) (hj : Internal g j)
    (edge : adjacent g i j) (q : Bool) {d : Dart e}
    (t : G.tail d = v i) (h : G.head d = v j) : Common g v i j (flank G q d) := by
  cases q with
  | true => exact s.lift i j hi hj edge d t h
  | false =>
    obtain ⟨k,hk,x,y,eq⟩ := s.lift j i hj hi edge.symm (rev d) h (by simpa [head])
    exact ⟨k,hk,y,x,eq⟩

theorem Stars.missing (s : Stars g G v) (ha : Internal g a) (aw : adjacent g a w)
    (missing : ¬ adjacent g u w) {z} (h : Common g v u a z) : z ≠ v w := by
  obtain ⟨k,_,x,y,eq⟩ := h
  intro e
  exact missing (s.localInj a k w ha y aw (eq.trans e) ▸ x)

def Narrow (g : Trace.Patch) :=
  ∀ k, k < g.ring → (insideNeighbors g k).length ≤ 4

theorem FansVerified.narrow (f : FansVerified g) : Narrow g := by
  obtain ⟨p,h⟩ := f
  have hs := (Bool.and_eq_true_iff.mp h).1
  intro k hk
  exact of_decide_eq_true (List.all_eq_true.mp hs _ (List.mem_range.mpr hk))

/-- If one vertex borders four successive path edges on the same side,
all four lifted triangles use a single completion position. An interior
position would shorten the path. A ring position would have five distinct
interior neighbors. This uses the actual stronger property of the list. -/
theorem Stars.no_fan (s : Stars g G v) (cap : Narrow g)
    (hu : Internal g u) (ha : Internal g a) (hb : Internal g b)
    (hc : Internal g c) (hw : Internal g w)
    (nd : [u,a,b,c,w].Nodup) (far : ¬ Within g 3 u w) {z}
    (ua : Common g v u a z) (ab : Common g v a b z)
    (bc : Common g v b c z) (cw : Common g v c w z) : False := by
  obtain ⟨k,hk,uk,ak,ek⟩ := ua
  obtain ⟨l,_,al,bl,el⟩ := ab
  obtain ⟨m,_,bm,cm,em⟩ := bc
  obtain ⟨r,_,cr,wr,er⟩ := cw
  have la := s.localInj _ _ _ ha al ak (el.trans ek.symm)
  subst l
  have mb := s.localInj _ _ _ hb bm bl (em.trans ek.symm)
  subst m
  have rc := s.localInj _ _ _ hc cr cm (er.trans ek.symm)
  subst r
  by_cases ring : k < g.ring
  · have sub : [u,a,b,c,w] ⊆ insideNeighbors g k := by
      simp only [List.cons_subset,List.nil_subset,and_true,mem_inside]
      exact ⟨⟨uk.symm,hu⟩,⟨ak.symm,ha⟩,⟨bl.symm,hb⟩,⟨cm.symm,hc⟩,wr.symm,hw⟩
    exact absurd (Nat.le_trans (nd.length_le_of_subset sub) (cap k ring)) (by simp)
  · exact far (.step hu uk (.step ⟨Nat.le_of_not_lt ring,hk⟩ wr.symm (.stay hw)))

end DFlat.Structure
