import DFlat.Plane.CellRead
import DFlat.Plane.CellTriangle
import DFlat.Plane.CellInstall

/-! A cell, with the replies of its children installed, returns a
single request and a bounded list of local colorings to its parent. -/
namespace DFlat.Plane.Rotation.Laminar
open Outside Recurrence.Tree Classical Tile
variable {n e f m k l : Nat} {G : Rotation n e f} {H : Rotation m k l}
  {L : List (List (Dart e))} {root : Fin (n+1)} {D : Domains n L}
  {c : Part n L} {v : Fin (m+1) → Fin (n+1)} {keep : Fin e → Prop}
  {cuts : ∀ i : Label L, Cut G root i.val} {r : G.Restriction H v keep}

open CellModes
variable {p : Placement G c} {cs : List (Part n L)}
abbrev Plans (n : Nat) (L : List (List (Dart e))) := Label L → RingRequest (Fin (n+1))

def LocalPaint (G : Rotation n e f) (D : Domains n L) (c : Part n L)
    (plans : Plans n L) (u : Palette n) :=
  ProperOn G (piece D c) u ∧
    ∀ i ∈ c.kids, ((plans i).rule (i.val.map G.tail)).allows u

def Reply (G : Rotation n e f) (D : Domains n L) (c : Part n L) (plans : Plans n L)
    (request : RingRequest (Fin (n+1))) (saved : List (Palette n)) :=
  match c.key with
  | none => ∃ u, saved = [u] ∧ LocalPaint G D c plans u
  | some i => Menu G i.val (LocalPaint G D c plans) request saved

namespace CellLayout
variable (t : CellLayout p r cuts) (F : t.board.Filling) (q : Requests p)
    (apart : Apart G L) (j : Fin (l+1))
noncomputable section

theorem outer_menu (faces : CellFaces D c cuts r)
    {i : Label L} (on : BoundaryFace r i.val (pieceSide c (cuts i)) j)
    (inc : IncidentRing c i) (star : hub (t.board.kind j) = true)
    (large : 4 ≤ i.val.length) {paint} (s : t.Solution F q (paint ∘ t.project F q apart))
    {ok : Palette n → Prop}
    (lift : ∀ u, Coloring (t.diskGraph F q apart j) u → ok (u ∘ t.read F q apart)) :
    ∃ plan saved, Menu G i.val ok plan saved := by
  have size := (congrArg rim (t.atRing faces on).1).trans (p.size i inc)
  have cut := cuts i
  obtain ⟨cy,free,bd,len,mem,_⟩ := on.polygon_cycle cut.cycle cut.chordless (t.board.poly j) size
  have hc := t.initial F q apart j s
  suffices ∃ plan saved, Menu G (polygonDarts r (t.board.poly j)) ok plan saved by
    obtain ⟨plan,saved,m⟩ := this
    exact ⟨_,_,m.transport len mem⟩
  have bound := cut.size
  by_cases four : rim (t.board.kind j) = 4
  · obtain ⟨order,edges⟩ := t.disk_four F q apart j faces star four
    rw [four] at bd
    exact square_menu (read:=t.read F q apart) (a:=t.original j 0) (b:=t.original j 1)
      (d:=t.original j 2) (g:=t.original j 3) cy free bd order edges hc lift
  · have five : rim (t.board.kind j) = 5 := by omega
    rw [five] at bd
    exact pentagon_menu (r:=t.indexRing j) cy free bd (t.disk_five F q apart j faces star five)
      hc (t.star_three F q apart j star five s) lift

include apart in
theorem respond (d : Decomposition G L root D cs) (hc : c ∈ cs) (faces : CellFaces D c cuts r)
    (image : ∀ x, x ∈ piece D c ↔ ∃ j, v j = x) (adj : ∀ a b, H.H a b ↔ G.H (v a) (v b))
    {plans : Plans n L} (installed : ∀ i ∈ c.kids, ofRequests q i = plans i)
    (outer : ∀ i, c.key = some i → q.drop i = none ∧ (4 ≤ i.val.length → hub (p.kind i) = true))
    {colors} (s : t.Solution F q colors) : ∃ plan saved, Reply G D c plans plan saved := by
  have base {u : Palette n} (proper : Coloring H.H (u ∘ v)) :
      ProperOn G (piece D c) u := by
    intro x hx y hy edge
    obtain ⟨a,rfl⟩ := (image _).mp hx
    obtain ⟨b,rfl⟩ := (image _).mp hy
    exact proper _ _ ((adj _ _).mpr edge)
  have good : LocalPaint G D c plans (t.pull F colors) := by
    refine ⟨base (t.pull_proper F q s),?_⟩
    intro z kid
    rw [← installed z kid,ofRequests_rule]
    exact t.pull_allows F q s faces apart z (.inr kid)
  unfold Reply
  cases key : c.key with
  | none => exact ⟨⟨0,0,none⟩,_,_,rfl,good⟩
  | some i =>
    have cut := cuts i
    have inc : IncidentRing c i := .inl key
    have small := cut.cycle.length
    by_cases eq : i.val.length = 3
    · apply triangle_menu cut.cycle eq good
      have on {x} (h : x ∈ i.val.map G.tail) : x ∈ piece D c :=
        List.mem_append_right _ (mem_parentRing.mpr ⟨i,key,by rwa [d.boundary]⟩)
      exact fun x hx y hy => good.1 x (on hx) y (on hy)
    have large : 4 ≤ i.val.length := by omega
    obtain ⟨j,on⟩ := faces.exposed i inc
    have star : hub (t.board.kind j) = true := by
      rw [(t.atRing faces on).1]; exact (outer i key).2 large
    obtain ⟨paint,rfl⟩ := t.descend F q apart s faces
    apply t.outer_menu F q apart j faces on inc star large s
    intro u paint
    have S := t.open_solution F q apart j faces star paint
    refine ⟨base (u:=t.pull F (u ∘ t.project F q apart)) (t.pull_open_proper F q S),?_⟩
    intro z kid
    rw [← installed z kid,ofRequests_rule]
    apply t.open_allows F q apart j faces star on paint (.inr kid)
    rintro rfl
    have self := ((d.direct c hc).1 i |>.mp kid).1
    rw [key] at self
    exact D.irrefl i self

end
end CellLayout

/-- One bottom-up step. No recursive work is charged for a cell with
fewer than four surviving vertices. Otherwise every coloring of the
one instance of order ≤ ceiling yields a reply to the parent. -/
theorem Decomposition.cell_step (d : Decomposition G L root D cs)
    (tri : G.Triangulated) (cuts : ∀ i : Label L, Cut G root i.val)
    (apart : Apart G L) (nonempty : L ≠ []) (hc : c ∈ cs)
    (plans : Plans n L) (valid : ∀ i ∈ c.kids, (plans i).Valid G i.val)
    (childHub : ∀ i ∈ c.kids, hub (plans i).kind = true → i.val.length = 5) :
    (∃ plan saved, Reply G D c plans plan saved) ∨
    ∃ z a b, ∃ S : Rotation z a b, S.Triangulated ∧ z+1 ≤ ceiling D.rim c ∧
      ∀ paint, Coloring S.H paint → ∃ plan saved, Reply G D c plans plan saved := by
  obtain ⟨p,q,installed,outer,charge,_⟩ := install d hc cuts plans valid childHub
  obtain ⟨v,inj,image,_⟩ := d.piece_enumeration tri cuts apart hc
  obtain ⟨_,H,simple,sphere,adj,r,_,faces⟩ := d.cell_map_exists tri cuts apart hc v inj image
  have floor := d.piece_floor tri cuts apart nonempty hc
  obtain ⟨t⟩ := faces.layout apart simple p
  obtain ⟨F⟩ := t.board.finish simple sphere (by omega)
  have reply {u} (s : t.Solution F q u) := t.respond F q apart d hc faces image adj installed outer s
  rcases t.solve F q faces apart with ⟨colors,s⟩ | ⟨a,b,S,T,solve⟩
  · exact .inl (reply s)
  · have le := t.remaining_le F q d faces apart (by omega) charge
    have pos := T.order
    exact .inr ⟨_,a,b,S,T,by omega,fun paint ok => reply (solve paint ok)⟩

#print axioms Decomposition.cell_step
end DFlat.Plane.Rotation.Laminar
