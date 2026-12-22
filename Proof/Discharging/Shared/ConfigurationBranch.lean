import DFlat.Structure.AllBelts
import DFlat.Charge.Restore
import DFlat.Structure.Induced
import CatalogueGame

/-! The graph-theoretic interface to the remaining local checks. The two
outcomes are actual dart cycles and mapped catalogue configurations.
No occurrence data on the *deleted* graph is assumed. -/
namespace DFlat.Structure
open Plane Plane.Rotation Simultaneous Outside

theorem catalogue_narrow (i : Fin 8202) : Narrow (catalogue i) := by
  unfold catalogue
  split
  · exact (verified ⟨i.val,by assumption⟩).narrow
  split
  · intro k hk
    change k < 3 at hk
    have h : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases h with rfl|rfl|rfl <;> decide
  · intro k hk
    change k < 4 at hk
    have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases h with rfl|rfl|rfl|rfl <;> decide

variable {n e f : Nat} {G : Rotation n e f}
  {i : Fin 8202} {v : Nat → Fin (n+1)}

structure Appears (G : Rotation n e f) (i : Fin 8202) (v : Nat → Fin (n+1)) : Prop where
  map : InternalMap (catalogue i) G v
  stars : Stars (catalogue i) G v
  neighbor : ∀ a, Internal (catalogue i) a → ∀ y, G.H (v a) y ↔
    ∃ b, b < (catalogue i).ring + (catalogue i).inner ∧
      adjacent (catalogue i) a b ∧ v b = y
  turns : G.Oriented v (start i) (rest i ++ [start i]) ∨
    G.mirror.Oriented v (start i) (rest i ++ [start i])

theorem catalogue_induced (t : G.Triangulated) (p : Appears G i v) :
    Reflects (catalogue i) G v ∨ ∃ ds, G.Obstructing ds ∧
      ∀ x ∈ ds.map G.tail, interior (catalogue i) v x :=
  induced_or_obstruction t p.map p.stars (catalogue_narrow i)
    (catalogue_properties i).diameter (catalogue_properties i).paths

noncomputable def ringAt (i : Fin 8202) (v : Nat → Fin (n+1)) : Ring (n+1) :=
  ⟨catalogue i,v 0,(List.range' 1 ((catalogue i).ring-1)).map v,by
    rw [List.length_cons,List.length_map,List.length_range']
    exact Nat.sub_add_cancel (catalogue_belt i).positive,(catalogue_properties i).size.2⟩

theorem catalogue_occurrence (t : G.Triangulated) (p : Appears G i v)
    (h : Reflects (catalogue i) G v) :
    Nonempty (G.Occurrence (interior (catalogue i) v) (catalogue i)
      (ringAt i v).a (ringAt i v).vs) := by
  have loc : G.Placement (catalogue i) v := ⟨p.map.inj,h,p.neighbor,p.stars.localInj⟩
  exact loc.occurrence ⟨t.unique,t.tri⟩ (catalogue_belt i) p.turns

abbrev Object (n e : Nat) := List (Dart e) ⊕ (Fin 8202 × (Nat → Fin (n+1)))

def support (G : Rotation n e f) : Object n e → Fin (n+1) → Prop
  | .inl ds => fun x => x ∈ ds.map G.tail
  | .inr (i,v) => interior (catalogue i) v

def obstruction (G : Rotation n e f) : Object n e → Prop
  | .inl ds => G.Obstructing ds
  | .inr _ => False

def shortCycle (G : Rotation n e f) : Object n e → Prop
  | .inl ds => G.Obstructing ds ∧ ds.length ≤ 4
  | .inr _ => False

def configuration (G : Rotation n e f) : Object n e → Prop
  | .inl _ => False
  | .inr (i,v) => Appears G i v

def induced (G : Rotation n e f) : Object n e → Prop
  | .inl _ => False
  | .inr (i,v) => Appears G i v ∧ Reflects (catalogue i) G v

noncomputable def rings : Object n e → Ring (n+1)
  | .inl _ => ringAt 0 (fun _ => 0)
  | .inr (i,v) => ringAt i v

theorem upgrade (t : G.Triangulated) (o) (p : configuration G o)
    (no : ¬ Charge.Graph.contains (support G) (obstruction G) (support G o)) :
    induced G o := by
  rcases o with ds|⟨i,v⟩
  · exact False.elim p
  refine ⟨p,?_⟩
  rcases catalogue_induced t (i := i) (v := v) p with h|⟨ds,obs,sub⟩
  · exact h
  · apply False.elim
    apply no
    refine ⟨.inl ds,obs,?_,sub⟩
    have pos := obs.1.length
    cases ds with
    | nil => simp at pos
    | cons x xs => exact ⟨G.tail x,by simp [support]⟩

theorem usable (t : G.Triangulated) (o) (h : induced G o) :
    Triangulated.restorable G (support G) rings o := by
  rcases o with ds|⟨i,v⟩
  · exact False.elim h
  · change Appears G i v ∧ Reflects (catalogue i) G v at h
    exact ⟨catalogue_occurrence t h.1 h.2,(catalogue_properties i).diameter,catalogue_d3 i⟩

variable {φ : Fin (n+1) → Fin (n+1) → Int}
  {rim Tri : Fin (n+1) → Fin (n+1) → Fin (n+1) → Prop}
  {gap : Fin (n+1) → Fin (n+1) → Fin (n+1) → Nat} {X : Fin (n+1) → Prop}

/-- Local discharging hypotheses imply the dichotomy of Corollary 3.4.
This statement does not yet charge time for finding the witnesses. -/
theorem dichotomy (t : G.Triangulated)
    (a : t.graph.EdgeChecks φ (support G) (shortCycle G) (configuration G) rim)
    (b : t.graph.FlatChecks (t.graph.finalCharge φ)
      (Charge.Graph.hit (support G) (shortCycle G) (configuration G)) gap X Tri) :
    Charge.Graph.linearFamily (support G) t.graph (t.graph.bounded (support G) (obstruction G)) ∨
    Charge.Graph.linearFamily (support G) t.graph (t.graph.bounded (support G) (induced G)) := by
  apply t.extract a b _ (upgrade t)
  rintro (ds|o) h
  · exact h.1
  · exact False.elim h

theorem configuration_branch (t : G.Triangulated)
    (many : Charge.Graph.linearFamily (support G) t.graph
      (t.graph.bounded (support G) (induced G))) :
    ∃ l : List (Object n e), l.Nodup ∧
      (∀ i ∈ l, t.graph.bounded (support G) (induced G) i) ∧
      G.NonTouching (support G) l ∧ n+1 ≤ 2 * Charge.Graph.packingFactor * l.length ∧
      (Charge.vertices (fun x => ¬ ∃ i ∈ l, support G i x)).length + l.length ≤ n+1 ∧
      ∀ c, Coloring (remove G.H (support G) l) c →
        ∃ d, Path (remove G.H (support G)) rings (25*scale*(l.length.log2+1)) l c [] d ∧
          Coloring G.H d :=
  t.restore_linear many (usable t)

#print axioms catalogue_induced
#print axioms catalogue_occurrence
#print axioms dichotomy
#print axioms configuration_branch
end DFlat.Structure
