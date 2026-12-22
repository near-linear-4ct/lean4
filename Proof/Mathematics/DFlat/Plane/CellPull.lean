import DFlat.Plane.CellLinks
import DFlat.Cycles.Replacement

/-! Pull a coloring of the contracted triangulation back through all
replacements at once. On shared vertices we use the original names. -/
namespace DFlat.Plane.Rotation.Laminar
open Outside Recurrence.Tree Classical Tile
variable {n e f m k l : Nat} {G : Rotation n e f} {H : Rotation m k l}
  {L : List (List (Dart e))} {root : Fin (n+1)} {D : Domains n L}
  {c : Part n L} {v : Fin (m+1) → Fin (n+1)} {keep : Fin e → Prop}
  {cuts : ∀ i : Label L, Cut G root i.val} {r : G.Restriction H v keep}

open DFlat.Cycles
variable {p : Placement G c}

def Requests.rule (q : Requests p) (i : Label L) : Replacement (Fin (n+1)) :=
  match q.drop i with
  | some y => .identify (p.start i) y
  | none =>
    if hub (p.kind i) then .apex (i.val.map G.tail)
    else .chords (p.start i) ((i.val.map G.tail).filter (· != p.start i))

namespace CellLayout
variable (t : CellLayout p r cuts) (F : t.board.Filling) (q : Requests p)
noncomputable section

theorem old_edge {a b} (ab : H.H a b) : F.result.H (t.old F a) (t.old F b) := by
  apply (F.adj _ _).mpr
  rw [old,old,F.vi.read_key _ (t.board.inl_mem_vertices a),
    F.vi.read_key _ (t.board.inl_mem_vertices b)]
  exact .inl ab

theorem fan_edge {j u} (fan : hub (t.board.kind j) = false)
    (hu : u < rim (t.board.kind j)) (ne : u ≠ 0) :
    F.result.H (t.old F (H.tail ((t.board.poly j).dart 0)))
      (t.old F (H.tail ((t.board.poly j).dart u))) := by
  apply (F.adj _ _).mpr
  rw [old,old,F.vi.read_key _ (t.board.inl_mem_vertices _),
    F.vi.read_key _ (t.board.inl_mem_vertices _)]
  exact t.board.fan fan hu ne

theorem star_edge {j u} (star : hub (t.board.kind j) = true)
    (hu : u < rim (t.board.kind j)) :
    F.result.H (t.center F j) (t.old F (H.tail ((t.board.poly j).dart u))) := by
  apply (F.adj _ _).mpr
  rw [center,old,F.vi.read_key _ ((t.board.inr_mem_vertices j).mpr star),
    F.vi.read_key _ (t.board.inl_mem_vertices _)]
  exact t.board.star star hu

theorem linked_edge (h : CellFaces D c cuts r) {a b} (link : t.linked F q a b) :
    F.result.H a b := by
  have go {x y : t.Node} {i : Label L} {z}
      (hx : t.name F x = some (p.start i)) (hy : t.name F y = some z)
      (drop : q.drop i = some z) : F.result.H x y := by
    obtain ⟨inc,fan,mem,ne,_⟩ := q.valid i z drop
    obtain ⟨j,on⟩ := h.exposed i inc
    obtain ⟨kind,start⟩ := t.atRing h on
    obtain ⟨u,hu,eq⟩ := (t.vertices on z).mp mem
    have edge := t.fan_edge F (j:=j) (kind.symm ▸ fan) hu
      (fun e => ne (eq.symm.trans (by rwa [e])))
    rw [t.name_inj F hx ((t.name_old F _).trans (congrArg some start)),
        t.name_inj F hy ((t.name_old F _).trans (congrArg some eq))]
    exact edge
  obtain ⟨i,x,y,X,Y,pair⟩ := link
  rcases pair with ⟨rfl,d⟩|⟨rfl,d⟩
  · exact go X Y d
  · obtain ⟨z,hz,he⟩ := go Y X d
    exact ⟨rev z,he,by rwa [rev_rev]⟩

structure Solution (colors : t.Node → Color) : Prop where
  same : ∀ a b, t.linked F q a b → colors a = colors b
  proper : ∀ a b, F.result.H a b → ¬t.linked F q a b → colors a ≠ colors b

/-- After opening the outer hole, only the remaining edge constraints are used. -/
structure OpenSolution (U : t.Node → Prop) (colors : t.Node → Color) : Prop where
  same : ∀ a b, t.linked F q a b → colors a = colors b
  kept : ∀ a, U (t.old F a)
  proper : ∀ a b, U a → U b → F.result.H a b → ¬t.linked F q a b → colors a ≠ colors b

theorem Solution.all {t : CellLayout p r cuts} {F : t.board.Filling} {q : Requests p}
    {colors} (s : t.Solution F q colors) : t.OpenSolution F q (fun _ => True) colors :=
  ⟨s.same,fun _ => trivial,fun a b _ _ => s.proper a b⟩

def backIndex (v : Fin (m+1) → Fin (n+1)) (x : Fin (n+1)) :=
  if h : ∃ i, v i = x then h.choose else 0

def pull (colors : t.Node → Color) (x : Fin (n+1)) :=
  colors (t.old F (backIndex v x))

theorem pull_old (colors : t.Node → Color) (a : Fin (m+1)) :
    t.pull F colors (v a) = colors (t.old F a) := by
  have h : ∃ i, v i = v a := ⟨a,rfl⟩
  rw [pull,backIndex,dite_eq_left h,r.vertex_inj _ _ h.choose_spec]

theorem pull_open_proper {U colors} (s : t.OpenSolution F q U colors) :
    Coloring H.H (t.pull F colors ∘ v) := by
  intro a b ab
  rw [Function.comp_apply,Function.comp_apply,pull_old,pull_old]
  apply s.proper _ _ (s.kept _) (s.kept _) (t.old_edge F ab)
  rintro ⟨i,x,y,X,Y,pair⟩
  rw [name_old] at X Y
  obtain rfl := Option.some.inj X
  obtain rfl := Option.some.inj Y
  obtain ⟨d,hd,he⟩ := ab
  exact (q.pair_on pair).2.2 ⟨r.lift d,by rw [r.tail,hd],by
    change G.tail (r.lift (rev d)) = _
    rw [r.tail,he]⟩

theorem pull_open_allows {U colors} (s : t.OpenSolution F q U colors) (h : CellFaces D c cuts r)
    (apart : Apart G L) (i : Label L) (inc : IncidentRing c i)
    (kept : ∀ j, BoundaryFace r i.val (pieceSide c (cuts i)) j →
      hub (t.board.kind j) = true → U (t.center F j)) :
    (q.rule i).allows (t.pull F colors) := by
  obtain ⟨j,on⟩ := h.exposed i inc
  obtain ⟨kind,start⟩ := t.atRing h on
  let a := H.tail ((t.board.poly j).dart 0)
  have named : t.name F (t.old F a) = some (p.start i) :=
    (t.name_old F _).trans (congrArg some start)
  have paint : t.pull F colors (p.start i) = colors (t.old F a) := by
    rw [← start,pull_old]
  unfold Requests.rule
  cases eq : q.drop i with
  | some y =>
    obtain ⟨u,_,ey⟩ := (t.vertices on y).mp (q.valid _ _ eq).2.2.1
    change t.pull F colors (p.start i) = t.pull F colors y
    rw [paint,← ey,pull_old]
    exact s.same _ _ ⟨i,_,_,named,t.name_old F _,.inl ⟨rfl,by rwa [ey]⟩⟩
  | none =>
    dsimp only
    split
    next isHub =>
      have star : hub (t.board.kind j) = true := by rwa [kind]
      refine ⟨colors (t.center F j),?_⟩
      intro y mem
      obtain ⟨u,hu,ey⟩ := (t.vertices on y).mp mem
      rw [← ey,pull_old]
      apply Ne.symm
      apply s.proper _ _ (kept j on star) (s.kept _) (t.star_edge F star hu)
      rintro ⟨_,_,_,bad,_⟩
      rw [t.name_center F star] at bad
      contradiction
    next notHub =>
      intro y mem
      obtain ⟨hy,ne⟩ := List.mem_filter.mp mem
      have different : y ≠ p.start i := by simpa using ne
      obtain ⟨u,hu,ey⟩ := (t.vertices on y).mp hy
      have fan : hub (t.board.kind j) = false := by simp [kind,notHub]
      rw [paint,← ey,pull_old]
      apply Ne.symm
      apply s.proper _ _ (s.kept _) (s.kept _) (t.fan_edge F fan hu (fun e => different (ey.symm.trans (by rwa [e]))))
      rintro ⟨z,x,w,X,_,pair⟩
      have eqX := Option.some.inj (X.symm.trans named)
      have same : z = i := Classical.byContradiction fun ne =>
        labels_disjoint apart ne x (q.pair_on pair).1 (eqX.symm ▸ p.onRing i inc)
      subst z
      rcases pair with ⟨_,bad⟩|⟨_,bad⟩ <;> rw [eq] at bad <;> contradiction

theorem pull_proper {colors} (s : t.Solution F q colors) :
    Coloring H.H (t.pull F colors ∘ v) := t.pull_open_proper F q s.all

theorem pull_allows {colors} (s : t.Solution F q colors) (h : CellFaces D c cuts r)
    (apart : Apart G L) (i : Label L) (inc : IncidentRing c i) :
    (q.rule i).allows (t.pull F colors) :=
  t.pull_open_allows F q s.all h apart i inc (fun _ _ _ => trivial)

end
end CellLayout
end DFlat.Plane.Rotation.Laminar
