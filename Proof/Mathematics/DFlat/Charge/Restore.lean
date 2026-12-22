import DFlat.Charge.FromRotation
import DFlat.Plane.Family

/-! Joining the counting implication of §6 to the simultaneous
reinsertion theorem. The input to the recursive call is represented
by isolating the removed vertices. The bound on the number of
surviving vertices concerns the induced graph on the complement. -/

namespace DFlat.Plane.Rotation.Triangulated
open Charge Outside Structure Simultaneous
variable {n e f : Nat} {G : Rotation n e f} (h : G.Triangulated)
    {Obj : Type} {support : Obj → Fin (n+1) → Prop} {xs : List Obj}
    {r : Obj → Ring (n+1)}

theorem nonTouching_of_pairwise
    (p : xs.Pairwise (fun i j => h.graph.apart (support i) (support j))) :
    G.NonTouching support xs := by
  let R := fun i j => i ≠ j → h.graph.apart (support i) (support j)
  have q : xs.Pairwise R := by apply List.Pairwise.imp _ p; exact fun {a b} e _ => e
  have w : xs.Pairwise (flip R) := by
    apply List.Pairwise.imp _ p
    exact fun {_ _} e _ => Graph.apart_sym _ e
  intro i hi j hj ne
  exact h.apart_iff.mp (q.forall_of_forall_of_flip (fun _ _ m => False.elim (m rfl)) w hi hj ne)

omit h in
theorem size_after_deletion (nd : xs.Nodup) (sep : G.NonTouching support xs)
    (p : ∀ i ∈ xs, G.Occurrence (support i) (r i).g (r i).a (r i).vs) :
    (vertices (fun x => ¬ ∃ i ∈ xs, support i x)).length + xs.length ≤ n+1 := by
  classical
  let pick := fun i => if q : i ∈ xs then G.tail (p i q).start else 0
  have inside (i) (m : i ∈ xs) : support i (pick i) := by
    simp only [pick,dite_eq_left m]
    exact ((p i m).cut _ (by simp)).1
  have inj : (xs.map pick).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro i j hi hj ne
    exact (sep i hi j hj ne _ _ (inside i hi) (inside j hj)).1
  let left := vertices (fun x => ¬ ∃ i ∈ xs, support i x)
  have nd' : (left ++ xs.map pick).Nodup := by
    rw [List.nodup_append]
    refine ⟨nodup_vertices _,inj,?_⟩
    intro u hu v hv eq
    subst v
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp hv
    exact mem_vertices.mp hu ⟨i,m,inside i m⟩
  have le := nd'.length_le_of_subset (l₂ := List.finRange (n+1)) (fun x _ => List.mem_finRange x)
  rw [List.length_append,List.length_map,List.length_finRange] at le
  exact le

/-- The hypotheses used for a chosen induced configuration. -/
def restorable (G : Rotation n e f) (support : Obj → Fin (n+1) → Prop)
    (r : Obj → Ring (n+1)) (i : Obj) :=
  Nonempty (G.Occurrence (support i) (r i).g (r i).a (r i).vs) ∧
    BoundedDiameter (r i).g 4 ∧ DReducible (r i).g 25

/-- The configuration branch shrinks the active vertex set by a constant
fraction and can lift any coloring of the recursive graph. -/
theorem restore_linear {P : Obj → Prop}
    (many : Charge.Graph.linearFamily support h.graph (h.graph.bounded support P))
    (valid : ∀ i, P i → restorable G support r i) :
    ∃ l : List Obj, l.Nodup ∧ (∀ i ∈ l, h.graph.bounded support P i) ∧
      G.NonTouching support l ∧
      n+1 ≤ 2 * Charge.Graph.packingFactor * l.length ∧
      (vertices (fun x => ¬ ∃ i ∈ l, support i x)).length + l.length ≤ n+1 ∧
      ∀ c, Coloring (remove G.H support l) c →
        ∃ d, Path (remove G.H support) r (25*scale*(l.length.log2+1)) l c [] d ∧ Coloring G.H d := by
  obtain ⟨l,nd,ok,pair,card⟩ := many
  have sep := h.nonTouching_of_pairwise pair
  have ready := fun i m => valid i (ok i m).1
  let p := fun i m => Classical.choice (ready i m).1
  refine ⟨l,nd,ok,sep,card,size_after_deletion (r := r) nd sep p,?_⟩
  exact fun c hc => restore_family h.sphere sep p (fun i m => (ready i m).2.1)
    (fun i m => (ready i m).2.2) hc

end DFlat.Plane.Rotation.Triangulated
