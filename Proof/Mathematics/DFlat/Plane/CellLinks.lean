import DFlat.Plane.CellFill
import DFlat.Plane.BulkLabels

/-! An equality request on a fan contracts its diagonal. Requests on
distinct faces cannot touch. The characterization of collapsed pairs
uses original vertex names and is independent of edge numbering. -/
namespace DFlat.Plane.Rotation.Laminar
open Outside Recurrence.Tree Classical Tile
variable {n e f m k l : Nat} {G : Rotation n e f} {H : Rotation m k l}
  {L : List (List (Dart e))} {root : Fin (n+1)} {D : Domains n L}
  {c : Part n L} {v : Fin (m+1) → Fin (n+1)} {keep : Fin e → Prop}
  {cuts : ∀ i : Label L, Cut G root i.val} {r : G.Restriction H v keep}

structure Requests (p : Placement G c) where
  drop : Label L → Option (Fin (n+1))
  valid : ∀ i y, drop i = some y → IncidentRing c i ∧ hub (p.kind i) = false ∧
    y ∈ i.val.map G.tail ∧ y ≠ p.start i ∧ ¬G.H (p.start i) y

namespace Requests
variable {p : Placement G c} (q : Requests p)
def pair (i : Label L) (x y : Fin (n+1)) :=
  (p.start i = x ∧ q.drop i = some y) ∨ (p.start i = y ∧ q.drop i = some x)

theorem pair_on {i : Label L} {x y} (a : q.pair i x y) :
    x ∈ i.val.map G.tail ∧ y ∈ i.val.map G.tail ∧ ¬G.H x y := by
  rcases a with ⟨rfl,b⟩|⟨rfl,b⟩
  · obtain ⟨inc,_,on,_,free⟩ := q.valid _ _ b
    exact ⟨p.onRing i inc,on,free⟩
  · obtain ⟨inc,_,on,_,free⟩ := q.valid _ _ b
    refine ⟨on,p.onRing i inc,?_⟩
    rintro ⟨d,hd,he⟩
    exact free ⟨rev d,he,by rwa [rev_rev]⟩

theorem pair_unique (apart : Apart G L) {i j : Label L} {x y z}
    (a : q.pair i x y) (b : q.pair j x z) : y = z := by
  have same : i = j := Classical.byContradiction fun ne =>
    labels_disjoint apart ne _ (q.pair_on a).1 (q.pair_on b).1
  subst j
  rcases a with ⟨rfl,h⟩|⟨rfl,h⟩ <;> rcases b with ⟨s,g⟩|⟨s,g⟩
  · exact Option.some.inj (h.symm.trans g)
  · exact False.elim ((q.valid _ _ g).2.2.2.1 rfl)
  · exact False.elim ((q.valid _ _ h).2.2.2.1 s.symm)
  · exact s

end Requests

namespace CellLayout
variable {p : Placement G c} (t : CellLayout p r cuts) (F : t.board.Filling) (q : Requests p)
noncomputable section

abbrev Node := Fin (t.board.vertices.length-1+1)
def old (a : Fin (m+1)) : t.Node := F.vi.key (.inl a)
def center (j : Fin (l+1)) : t.Node := F.vi.key (.inr j)
def name (x : t.Node) : Option (Fin (n+1)) := (F.vi.read x).elim (some ∘ v) (fun _ => none)
@[simp] theorem name_old (a : Fin (m+1)) : t.name F (t.old F a) = some (v a) := by
  rw [name,old,F.vi.read_key _ (t.board.inl_mem_vertices a)]
  rfl

theorem name_center {j} (hubbed : hub (t.board.kind j) = true) :
    t.name F (t.center F j) = none := by
  rw [name,center,F.vi.read_key _ ((t.board.inr_mem_vertices j).mpr hubbed)]
  rfl

theorem name_inj {a b : t.Node} {x} (ha : t.name F a = some x)
    (hb : t.name F b = some x) : a = b := by
  unfold name at ha hb
  cases ea : F.vi.read a with
  | inr j => rw [ea] at ha; contradiction
  | inl i =>
    cases eb : F.vi.read b with
    | inr j => rw [eb] at hb; contradiction
    | inl u =>
      rw [ea] at ha
      rw [eb] at hb
      have eq := r.vertex_inj i u (Option.some.inj (ha.trans hb.symm))
      subst u
      exact (F.vi.key_read a).symm.trans ((congrArg F.vi.key (ea.trans eb.symm)).trans
        (F.vi.key_read b))

def linked (a b : t.Node) :=
  ∃ i x y, t.name F a = some x ∧ t.name F b = some y ∧ q.pair i x y

theorem linked_symm {a b} (h : t.linked F q a b) : t.linked F q b a := by
  obtain ⟨i,x,y,u,w,h⟩ := h
  refine ⟨i,y,x,w,u,?_⟩
  exact Or.symm h

def kill (e : Fin t.board.edges.length) :=
  decide (t.linked F q (F.result.tail (e,false)) (F.result.tail (e,true)))

theorem killed (d : Dart t.board.edges.length) :
    t.kill F q d.1 = true ↔ t.linked F q (F.result.tail d) (F.result.head d) := by
  rw [kill,decide_eq_true_eq]
  rcases d with ⟨e,(_|_)⟩
  · exact Iff.rfl
  · exact ⟨t.linked_symm F q,t.linked_symm F q⟩

theorem matching (apart : Apart G L) : Bulk.Matching F.result (t.kill F q) := by
  refine ⟨F.tri,?_⟩
  intro a b ha hb same
  obtain ⟨i,x,y,X,Y,pair⟩ := (t.killed F q a).mp ha
  obtain ⟨j,u,z,U,Z,pair'⟩ := (t.killed F q b).mp hb
  rw [same] at X
  have eq := Option.some.inj (X.symm.trans U)
  subst u
  have eq' := q.pair_unique apart pair pair'
  subst z
  exact F.tri.unique _ _ same (t.name_inj F Y Z)

end
end CellLayout
end DFlat.Plane.Rotation.Laminar
