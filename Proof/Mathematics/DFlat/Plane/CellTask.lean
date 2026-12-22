import DFlat.Plane.CellPull
import DFlat.Plane.BulkMinor
import DFlat.Plane.CellBudget
import DFlat.Plane.CellFloor

/-! Reduction of a single cell to at most one triangulation instance.
The size bound applies to the actual vertex count after contraction.
For fewer than four labels we use their indices as colors. -/
namespace DFlat.Plane.Rotation.Laminar
open Outside Recurrence.Tree Classical Tile
variable {n e f m k l : Nat} {G : Rotation n e f} {H : Rotation m k l}
  {L : List (List (Dart e))} {root : Fin (n+1)} {D : Domains n L}
  {c : Part n L} {v : Fin (m+1) → Fin (n+1)} {keep : Fin e → Prop}
  {cuts : ∀ i : Label L, Cut G root i.val} {r : G.Restriction H v keep}

variable {p : Placement G c} {cs : List (Part n L)}
namespace CellLayout
variable (t : CellLayout p r cuts) (F : t.board.Filling) (q : Requests p)
noncomputable section

abbrev remaining := (Bulk.vertices F.result (t.kill F q)).length

theorem minor_solution (faces : CellFaces D c cuts r) (apart : Apart G L)
    (paint : Fin (t.remaining F q-1+1) → Color)
    (different : ∀ x y, F.result.H x y →
      (t.matching F q apart).minorMap x ≠ (t.matching F q apart).minorMap y →
      paint ((t.matching F q apart).minorMap x) ≠ paint ((t.matching F q apart).minorMap y)) :
    t.Solution F q (paint ∘ (t.matching F q apart).minorMap) := by
  let M := t.matching F q apart
  constructor
  · intro x y link
    obtain ⟨d,dx,dy⟩ := t.linked_edge F q faces link
    apply congrArg paint
    apply (M.minorMap_eq_iff x y).mpr
    exact .inr ⟨d,(t.killed F q d).mpr (by rw [Rotation.head,dx,dy];exact link),dx,dy⟩
  · intro x y adj sep
    apply different x y adj
    intro eq
    rcases (M.minorMap_eq_iff x y).mp eq with rfl|⟨d,hd,rfl,rfl⟩
    · obtain ⟨d,hx,hy⟩ := adj
      exact F.tri.noLoop d (hx.trans hy.symm)
    · exact sep ((t.killed F q d).mp hd)

theorem solve (faces : CellFaces D c cuts r) (apart : Apart G L) :
    (∃ colors, t.Solution F q colors) ∨
    ∃ a b, ∃ S : Rotation (t.remaining F q-1) a b, S.Triangulated ∧
      ∀ paint, Coloring S.H paint →
        t.Solution F q (paint ∘ (t.matching F q apart).minorMap) := by
  by_cases big : 4 ≤ t.remaining F q
  · obtain ⟨a,b,S,tri,φ,rfl,_,adj⟩ := (t.matching F q apart).triangulated_minor big
    exact .inr ⟨a,b,S,tri,fun paint ok => t.minor_solution F q faces apart paint
      (fun x y e ne => ok _ _ (adj x y ⟨e,ne⟩))⟩
  · let paint (x : Fin (t.remaining F q-1+1)) : Color := ⟨x.val,by omega⟩
    exact .inl ⟨_,t.minor_solution F q faces apart paint
      (fun _ _ _ ne eq => ne (Fin.ext (congrArg (fun c : Color => c.val) eq)))⟩

theorem remaining_le (decomp : Decomposition G L root D cs) (faces : CellFaces D c cuts r)
    (apart : Apart G L) (size : (piece D c).length = m+1)
    (childHub : ∀ i ∈ c.kids, hub (p.kind i) = true → i.val.length = 5) :
    t.remaining F q ≤ ceiling D.rim c := by
  have bound := t.vertices_le_ceiling decomp faces size childHub
  have eq := (t.matching F q apart).counts.1
  have pos := F.tri.order
  unfold remaining
  omega
end
end CellLayout

def Accepts {D : Domains n L} (q : Requests p) (colors : Fin (n+1) → Color) :=
  (∀ x ∈ piece D c, ∀ y ∈ piece D c, G.H x y → colors x ≠ colors y) ∧
    ∀ i, IncidentRing c i → (q.rule i).allows colors

theorem Decomposition.reduce_cell (decomp : Decomposition G L root D cs)
    (tri : G.Triangulated) (cuts : ∀ i : Label L, Cut G root i.val) (apart : Apart G L)
    (nonempty : L ≠ []) (hc : c ∈ cs) (q : Requests p)
    (childHub : ∀ i ∈ c.kids, hub (p.kind i) = true → i.val.length = 5) :
    (∃ colors, Accepts (D:=D) q colors) ∨
    ∃ z a b, ∃ S : Rotation z a b, S.Triangulated ∧ z+1 ≤ ceiling D.rim c ∧
      ∃ restore : (Fin (z+1) → Color) → Fin (n+1) → Color,
        ∀ paint, Coloring S.H paint → Accepts (D:=D) q (restore paint) := by
  obtain ⟨v,inj,image,_⟩ := decomp.piece_enumeration tri cuts apart hc
  obtain ⟨_,H,simple,sphere,adj,r,_,faces⟩ := decomp.cell_map_exists tri cuts apart hc v inj image
  have floor := decomp.piece_floor tri cuts apart nonempty hc
  obtain ⟨t⟩ := faces.layout apart simple p
  obtain ⟨F⟩ := t.board.finish simple sphere (by omega)
  have pull {colors} (s : t.Solution F q colors) : Accepts (D:=D) q (t.pull F colors) := by
    refine ⟨?_,t.pull_allows F q s faces apart⟩
    intro x hx y hy e
    obtain ⟨a,rfl⟩ := (image x).mp hx
    obtain ⟨b,rfl⟩ := (image y).mp hy
    exact t.pull_proper F q s a b ((adj _ _).mpr e)
  rcases t.solve F q faces apart with ⟨_,s⟩ | ⟨a,b,S,T,solve⟩
  · exact .inl ⟨_,pull s⟩
  · have le := t.remaining_le F q decomp faces apart (by omega) childHub
    have pos := T.order
    exact .inr ⟨_,a,b,S,T,by omega,fun paint => t.pull F (paint ∘ (t.matching F q apart).minorMap),
      fun paint ok => pull (solve paint ok)⟩

#print axioms Decomposition.reduce_cell
end DFlat.Plane.Rotation.Laminar
