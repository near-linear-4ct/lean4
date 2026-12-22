import DFlat.Plane.CellUp
import DFlat.Plane.CellPalette
import DFlat.Plane.CellPaste

/-! In the reverse sweep, the unique parent's color assignment
determines the child's local choice by finite palette lookup. -/
namespace DFlat.Plane.Rotation.Laminar
open Outside Recurrence.Tree Classical Tile
variable {n e f m k l : Nat} {G : Rotation n e f} {H : Rotation m k l}
  {L : List (List (Dart e))} {root : Fin (n+1)} {D : Domains n L}
  {c : Part n L} {v : Fin (m+1) → Fin (n+1)} {keep : Fin e → Prop}
  {cuts : ∀ i : Label L, Cut G root i.val} {r : G.Restriction H v keep}

open CellModes Recurrence
variable {cs : List (Part n L)} {K : Nat}

abbrev Paintings (n : Nat) (L : List (List (Dart e))) := Store (Label L) (Palette n)

def selectLocal (G : Rotation n e f) (D : Domains n L) (cs : List (Part n L))
    (bank : Bank n L) (c : Part n L) (s : Paintings n L) (v : Palette n) :=
  LocalPaint G D c (planOf bank) v ∧
    (c.key = none → (bank none).saved = [v]) ∧
    ∀ parent ∈ cs, ∀ i ∈ parent.kids, c.key = some i →
      (∃ u f, choosePalette (i.val.map G.tail) (s parent.key) (bank c.key).saved = some (u,f) ∧
        v = f ∘ u) ∧ ∀ x ∈ i.val.map G.tail, v x = s parent.key x

namespace Decomposition
variable (d : Decomposition G L root D cs)
include d

theorem select_pass (cuts : ∀ i : Label L, Cut G root i.val) (apart : Apart G L)
    (bank : Bank n L) (ready : ∀ c ∈ cs, record G D c bank (bank c.key)) :
    Pass cs (fun c p => earlier p c) (selectLocal G D cs bank) := by
  refine ⟨?_,fun _ hc => d.no_self hc,?_⟩
  · rintro c _ s t same v ⟨good,top,agree⟩
    refine ⟨good,top,?_⟩
    intro p hp i kid key
    rw [← same p hp ⟨i,kid,key⟩]
    exact agree p hp i kid key
  · intro c hc s prev
    have reply := ready c hc
    unfold record at reply
    cases key : c.key with
    | none =>
      unfold Reply at reply
      rw [key] at reply
      obtain ⟨u,eq,h⟩ := reply
      exact ⟨u,h,fun _ => eq,by intro p hp i _ bad;rw [key] at bad;contradiction⟩
    | some i =>
      obtain ⟨a,ha⟩ := (cuts i).cycle.nonempty
      obtain ⟨inc⟩ := d.ring_incidence cuts apart i ha
      have parent := (prev inc.parent inc.parent_mem ⟨i,inc.parent_kid,key⟩).1
      have sub : i.val.map G.tail ⊆ piece D inc.parent := by
        intro x mem
        exact own_subset_piece (d.parent_owns_ring inc.parent_mem inc.parent_kid (by rwa [d.boundary]))
      have proper : ProperOn G (i.val.map G.tail) (s inc.parent.key) :=
        fun x hx y hy => parent.1 x (sub hx) y (sub hy)
      have allowed : ((bank c.key).plan.rule (i.val.map G.tail)).allows (s inc.parent.key) := by
        rw [key];exact parent.2 i inc.parent_kid
      obtain ⟨_,u,f,eq,_,_,_,agree,good⟩ := reply.choose key _ proper allowed
      refine ⟨_,good,fun bad => by rw [key] at bad;contradiction,?_⟩
      intro p hp j kid h
      have same := Option.some.inj (h.symm.trans key)
      subst j
      rw [inc.unique_parent p hp kid]
      exact ⟨⟨u,f,eq,rfl⟩,agree⟩

theorem select_sweep (tri : G.Triangulated) (cuts : ∀ i : Label L, Cut G root i.val)
    (apart : Apart G L) (bank : Bank n L) (ready : ∀ c ∈ cs, record G D c bank (bank c.key))
    (order : List (Part n L)) (perm : order.Perm cs)
    (prior : order.Pairwise fun a b => ∀ i ∈ a.kids, b.key ≠ some i) (s : Paintings n L) :
    ∃ t, Sweep (selectLocal G D cs bank) order.reverse s t ∧
      Coloring G.H (d.paste (fun c _ => t c.key)) := by
  have pairs : order.reverse.Pairwise (fun a b => ¬earlier b a) :=
    List.pairwise_reverse.mpr (prior.imp fun h ⟨i,kid,key⟩ => h i kid key)
  obtain ⟨t,trace,final⟩ := (d.select_pass cuts apart bank ready).run order.reverse s
    ((List.reverse_perm _).trans perm) (d.keys_nodup apart) pairs
  refine ⟨t,trace,d.paste_coloring tri cuts apart _ (fun c h => (final c h).1.1) ?_⟩
  intro c hc p hp i key kid
  exact ((final c hc).2.2 p hp i kid key).2

theorem both_sweeps (tri : G.Triangulated) (cuts : ∀ i : Label L, Cut G root i.val)
    (apart : Apart G L) (many : n+1 ≤ K * L.length) (solve : CanSolve n K)
    (order : List (Part n L)) (perm : order.Perm cs)
    (prior : order.Pairwise fun a b => ∀ i ∈ a.kids, b.key ≠ some i)
    (start : Bank n L) (s : Paintings n L) :
    ∃ bank t, Sweep (record G D) order start bank ∧
      Sweep (selectLocal G D cs bank) order.reverse s t ∧
      Coloring G.H (d.paste (fun c _ => t c.key)) := by
  obtain ⟨bank,up,ready⟩ := d.record_sweep tri cuts apart many solve order perm prior start
  obtain ⟨t,down,good⟩ := d.select_sweep tri cuts apart bank ready order perm prior s
  exact ⟨bank,t,up,down,good⟩

#print axioms both_sweeps
end Decomposition
end DFlat.Plane.Rotation.Laminar
