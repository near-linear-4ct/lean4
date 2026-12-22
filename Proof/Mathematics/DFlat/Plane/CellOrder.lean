import DFlat.Plane.Decompose

/-! Every cell key is either already in the traversal's pending list or
introduced by its parent cell. Reversing the traversal visits children
before their parent. -/
namespace DFlat.Recurrence.Tree
variable {α β : Type} {rim : β → Rim} {todo : List (Option β)} {cs : List (Cell α β)}

theorem Layout.keys_perm (layout : Layout rim todo cs) :
    (cs.map Cell.key).Perm (todo ++ (cs.flatMap Cell.kids).map some) := by
  induction layout with
  | nil => exact .refl _
  | @cons c todo cs _ _ ih =>
    simp only [List.map_cons,List.cons_append,List.flatMap_cons,List.map_append]
    apply List.Perm.cons
    apply ih.trans
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁:=c.kids.map some) (l₂:=todo)).append_right (cs.flatMap Cell.kids |>.map some)

theorem Layout.reverse_children_order (layout : Layout rim todo cs) (nd : (cs.map Cell.key).Nodup) :
    cs.reverse.Pairwise (fun a b => ∀ i ∈ a.kids, b.key ≠ some i) := by
  apply List.pairwise_reverse.mpr
  induction layout with
  | nil => exact .nil
  | @cons c todo cs _ rest ih =>
    obtain ⟨unused,tail⟩ := List.nodup_cons.mp nd
    refine List.pairwise_cons.mpr ⟨?_,ih tail⟩
    intro b hb i hi eq
    have child : i ∈ cs.flatMap Cell.kids := List.mem_flatMap.mpr ⟨b,hb,hi⟩
    have key := rest.keys_perm.mem_iff.mpr (List.mem_append_right _ (List.mem_map_of_mem child))
    exact unused (eq.symm ▸ key)

end DFlat.Recurrence.Tree

namespace DFlat.Plane.Rotation.Laminar.Decomposition
open Recurrence.Tree
variable {n e f : Nat} {G : Rotation n e f} {L : List (List (Dart e))}
  {root : Fin (n+1)} {D : Domains n L} {cs : List (Part n L)} (d : Decomposition G L root D cs)
include d

theorem keys_perm : (cs.map Cell.key).Perm (none :: L.attach.map some) :=
  d.preorder.keys_perm.trans ((List.Perm.refl [none]).append (d.children.map some))

theorem keys_nodup (apart : Apart G L) : (cs.map Cell.key).Nodup := by
  have nd : L.Nodup := by
    apply List.Pairwise.imp_of_mem _ apart
    intro ds es hd he far eq
    subst es
    let i : Label L := ⟨ds,hd⟩
    obtain ⟨x,hx⟩ := D.first i
    have m : x ∈ ds.map G.tail := (d.boundary i) ▸ hx
    exact (far x x m m).1 rfl
  have labels : L.attach.Nodup := by
    rw [← List.attach_map_subtype_val L] at nd
    exact (List.pairwise_map.mp nd).imp (fun h e => h (congrArg Subtype.val e))
  apply d.keys_perm.nodup_iff.mpr
  refine List.nodup_cons.mpr ⟨by simp,?_⟩
  exact List.pairwise_map.mpr (labels.imp (fun ne eq => ne (Option.some.inj eq)))

theorem reverse_children_order (apart : Apart G L) :
    cs.reverse.Pairwise (fun a b => ∀ i ∈ a.kids, b.key ≠ some i) :=
  d.preorder.reverse_children_order (d.keys_nodup apart)

theorem child_cell_exists (i : Label L) : ∃ c ∈ cs, c.key = some i := by
  apply List.mem_map.mp
  exact d.keys_perm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_attach _ _)))

theorem root_cell_exists : ∃ c ∈ cs, c.key = none := by
  apply List.mem_map.mp
  exact d.keys_perm.mem_iff.mpr List.mem_cons_self

end DFlat.Plane.Rotation.Laminar.Decomposition
