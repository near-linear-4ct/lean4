import DFlat.Plane.CellTask
import DFlat.Plane.BoardDisk
import DFlat.Plane.DiskImage

/-! Kempe exchanges are performed on the contracted cell with its
outer apex deleted. Each fiber is still connected after this deletion,
so the disk order of the outer ring survives. -/
namespace DFlat.Plane.Rotation.Laminar
open Outside Recurrence.Tree Classical Tile
variable {n e f m k l : Nat} {G : Rotation n e f} {H : Rotation m k l}
  {L : List (List (Dart e))} {root : Fin (n+1)} {D : Domains n L}
  {c : Part n L} {v : Fin (m+1) → Fin (n+1)} {keep : Fin e → Prop}
  {cuts : ∀ i : Label L, Cut G root i.val} {r : G.Restriction H v keep}

namespace CellLayout
variable {p : Placement G c} (t : CellLayout p r cuts) (F : t.board.Filling) (q : Requests p)
    (apart : Apart G L) (j : Fin (l+1))
noncomputable section

abbrev project := (t.matching F q apart).minorMap
def diskGraph := imageGraph (F.openGraph j) (t.project F q apart)

theorem not_pole (star : hub (t.board.kind j) = true) {x y}
    (named : t.name F x = some y) : x ≠ F.pole j := by
  intro eq
  rw [eq] at named
  have bad := (t.name_center F star).symm.trans named
  contradiction

theorem collapsed (faces : CellFaces D c cuts r) (a b : t.Node) :
    t.project F q apart a = t.project F q apart b ↔ a = b ∨ t.linked F q a b := by
  rw [project,Bulk.Matching.minorMap_eq_iff]
  constructor
  · rintro (rfl|⟨d,gone,rfl,rfl⟩)
    · exact .inl rfl
    · exact .inr ((t.killed F q d).mp gone)
  · rintro (rfl|link)
    · exact .inl rfl
    · obtain ⟨d,dx,dy⟩ := t.linked_edge F q faces link
      exact .inr ⟨d,(t.killed F q d).mpr (by rw [Rotation.head,dx,dy];exact link),dx,dy⟩

theorem fibers (faces : CellFaces D c cuts r) (star : hub (t.board.kind j) = true)
    (a : Fin (t.remaining F q-1+1)) :
    Connected (F.openGraph j) (fun x => t.project F q apart x = a) := by
  intro x y hx hy
  rcases (t.collapsed F q apart faces _ _).mp (hx.trans hy.symm) with rfl|link
  · exact .stay hx
  · have edge := t.linked_edge F q faces link
    obtain ⟨_,_,_,u,w,_⟩ := link
    exact .edge ⟨edge,t.not_pole F j star u,t.not_pole F j star w⟩ hx hy

theorem disk_order (faces : CellFaces D c cuts r) (star : hub (t.board.kind j) = true)
    {es : List (t.Node × t.Node)} (order : DiskOrder (F.openGraph j) es) :
    DiskOrder (t.diskGraph F q apart j)
      (es.map fun a => (t.project F q apart a.1,t.project F q apart a.2)) :=
  order.image _ (t.fibers F q apart j faces star)

theorem open_solution (faces : CellFaces D c cuts r) (star : hub (t.board.kind j) = true)
    {colors} (paint : Coloring (t.diskGraph F q apart j) colors) :
    t.OpenSolution F q (fun x => x ≠ F.pole j) (colors ∘ t.project F q apart) := by
  refine ⟨fun a b link => congrArg colors ((t.collapsed F q apart faces a b).mpr (.inr link)),
    fun a => t.not_pole F j star (t.name_old F a),?_⟩
  intro a b ha hb edge sep
  refine paint _ _ ⟨?_,a,b,⟨edge,ha,hb⟩,rfl,rfl⟩
  intro eq
  rcases (t.collapsed F q apart faces a b).mp eq with rfl|link
  · obtain ⟨d,dx,dy⟩ := edge
    exact F.tri.noLoop d (dx.trans dy.symm)
  · exact sep link

theorem open_allows (faces : CellFaces D c cuts r) (star : hub (t.board.kind j) = true)
    {i : Label L} (on : BoundaryFace r i.val (pieceSide c (cuts i)) j)
    {colors} (paint : Coloring (t.diskGraph F q apart j) colors)
    {z : Label L} (incident : IncidentRing c z) (ne : i ≠ z) :
    (q.rule z).allows (t.pull F (colors ∘ t.project F q apart)) := by
  apply t.pull_open_allows F q (t.open_solution F q apart j faces star paint) faces apart z incident
  intro h bd hubbed eq
  have bad := congrArg F.vi.read eq
  change F.vi.read (F.vi.key (.inr h)) = F.vi.read (F.vi.key (.inr j)) at bad
  rw [F.vi.read_key _ ((t.board.inr_mem_vertices h).mpr hubbed),
    F.vi.read_key _ ((t.board.inr_mem_vertices j).mpr star)] at bad
  exact faces.distinct i z ne j h on bd (Sum.inr.inj bad).symm

theorem initial {colors} (s : t.Solution F q (colors ∘ t.project F q apart)) :
    Coloring (t.diskGraph F q apart j) colors := by
  rintro _ _ ⟨ne,x,y,edge,rfl,rfl⟩
  apply s.proper x y edge.1
  intro link
  obtain ⟨d,hx,hy⟩ := edge.1
  apply ne
  apply ((t.matching F q apart).minorMap_eq_iff _ _).mpr
  exact .inr ⟨d,(t.killed F q d).mpr (by rw [Rotation.head,hx,hy];exact link),hx,hy⟩

theorem descend {colors} (s : t.Solution F q colors) (faces : CellFaces D c cuts r) :
    ∃ paint, paint ∘ t.project F q apart = colors := by
  let φ := t.project F q apart
  let paint (y) := if h : ∃ x, φ x = y then colors h.choose else 0
  refine ⟨paint,funext fun x => ?_⟩
  have h : ∃ z, φ z = φ x := ⟨x,rfl⟩
  change paint (φ x) = colors x
  rw [show paint (φ x) = colors h.choose from dite_eq_left h]
  rcases (t.collapsed F q apart faces _ _).mp h.choose_spec with eq|link
  · exact congrArg colors eq
  · exact s.same _ _ link

theorem projected_edge (faces : CellFaces D c cuts r) {a b : Fin (m+1)}
    (old : H.H a b) : t.project F q apart (t.old F a) ≠ t.project F q apart (t.old F b) := by
  intro eq
  obtain ⟨d,dx,dy⟩ := old
  rcases (t.collapsed F q apart faces _ _).mp eq with same|⟨i,x,y,X,Y,pair⟩
  · have inj := congrArg (t.name F) same
    rw [name_old,name_old] at inj
    have ab := r.vertex_inj _ _ (Option.some.inj inj)
    obtain ⟨d,hx,hy⟩ := t.old_edge F (a:=a) (b:=b) ⟨d,dx,dy⟩
    exact F.tri.noLoop d (hx.trans ((congrArg (t.old F) ab).trans hy.symm))
  · rw [name_old] at X Y
    obtain rfl := Option.some.inj X
    obtain rfl := Option.some.inj Y
    exact (q.pair_on pair).2.2 ⟨r.lift d,by rw [r.tail,dx],by
      change G.tail (r.lift (rev d)) = _
      rw [r.tail,dy]⟩

theorem rim_ne (faces : CellFaces D c cuts r) {u} (hu : u < rim (t.board.kind j)) :
    t.project F q apart (F.point j u) ≠
      t.project F q apart (F.point j (successor (t.board.kind j) u)) := by
  apply t.projected_edge F q apart faces
  refine ⟨(t.board.poly j).dart u,rfl,?_⟩
  rw [← (t.board.poly j).next u hu,H.follows]

end
end CellLayout
end DFlat.Plane.Rotation.Laminar
