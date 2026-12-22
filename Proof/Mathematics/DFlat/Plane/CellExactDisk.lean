import DFlat.Plane.CellReply

/-! The outer apex is a singleton fiber of the quotient. Deleting its
compact label therefore gives the graph used by the disk menu. -/
namespace DFlat.Plane.Rotation.Laminar.CellLayout
open Outside Tile Classical
variable {n e f m k l : Nat} {G : Rotation n e f} {H : Rotation m k l}
  {L : List (List (Dart e))} {root : Fin (n+1)} {D : Domains n L}
  {c : Part n L} {v : Fin (m+1) → Fin (n+1)} {keep : Fin e → Prop}
  {cuts : ∀ i : Label L, Cut G root i.val} {r : G.Restriction H v keep}
  {p : Placement G c} (t : CellLayout p r cuts) (F : t.board.Filling) (q : Requests p)
  (apart : Apart G L) (j : Fin (l+1))

theorem apex_fiber (faces : CellFaces D c cuts r)
    (star : hub (t.board.kind j) = true) {a : t.Node} :
    t.project F q apart a = t.project F q apart (F.pole j) ↔ a = F.pole j := by
  refine ⟨fun eq => ?_,fun eq => congrArg (t.project F q apart) eq⟩
  rcases (t.collapsed F q apart faces _ _).mp eq with same|⟨_,_,_,_,atPole,_⟩
  · exact same
  · change t.name F (t.center F j) = some _ at atPole
    rw [t.name_center F star] at atPole
    contradiction

theorem exact_disk (faces : CellFaces D c cuts r) (star : hub (t.board.kind j) = true)
    (Q : Fin (t.remaining F q-1+1) → Fin (t.remaining F q-1+1) → Prop)
    (exact : ∀ a b, Q a b ↔ imageGraph F.result.H (t.project F q apart) a b) :
    ∀ a b, t.diskGraph F q apart j a b ↔
      Q a b ∧ a ≠ t.project F q apart (F.pole j) ∧ b ≠ t.project F q apart (F.pole j) := by
  intro a b
  constructor
  · rintro ⟨different,x,y,⟨adj,xGood,yGood⟩,rfl,rfl⟩
    exact ⟨(exact _ _).mpr ⟨different,x,y,adj,rfl,rfl⟩,
      fun eq => xGood ((t.apex_fiber F q apart j faces star).mp eq),
      fun eq => yGood ((t.apex_fiber F q apart j faces star).mp eq)⟩
  · rintro ⟨adj,aGood,bGood⟩
    obtain ⟨different,x,y,e,rfl,rfl⟩ := (exact _ _).mp adj
    exact ⟨different,x,y,⟨e,fun eq => aGood (congrArg (t.project F q apart) eq),
      fun eq => bGood (congrArg (t.project F q apart) eq)⟩,rfl,rfl⟩

include apart in
theorem outer_large (faces : CellFaces D c cuts r) {i : Label L}
    (on : BoundaryFace r i.val (pieceSide c (cuts i)) j)
    (size : 4 ≤ rim (t.board.kind j)) (noDrop : q.drop i = none) :
    4 ≤ t.remaining F q := by
  let point (a : Fin 4) := F.point j a.val
  let image (a : Fin 4) := t.project F q apart (point a)
  have original a : t.name F (point a) = some (t.original j a.val) := t.name_old F _
  have onRim (a : Fin 4) : t.original j a.val ∈ i.val.map G.tail :=
    (t.vertices on _).mpr ⟨a.val,Nat.lt_of_lt_of_le a.isLt size,rfl⟩
  have inject (a b : Fin 4) (eq : image a = image b) : a = b := by
    rcases (t.collapsed F q apart faces _ _).mp eq with same|⟨k,x,y,px,py,pair⟩
    · have h := congrArg F.vi.read same
      change F.vi.read (F.vi.key (.inl (H.tail ((t.board.poly j).dart a.val)))) =
        F.vi.read (F.vi.key (.inl (H.tail ((t.board.poly j).dart b.val)))) at h
      rw [F.vi.read_key _ (t.board.inl_mem_vertices _),F.vi.read_key _ (t.board.inl_mem_vertices _)] at h
      exact Fin.ext ((t.board.poly j).simple _ _ (Nat.lt_of_lt_of_le a.isLt size) (Nat.lt_of_lt_of_le b.isLt size)
        (Sum.inl.inj h))
    · have eqx := Option.some.inj (px.symm.trans (original a))
      have same : k = i := Classical.byContradiction fun ne =>
        labels_disjoint apart ne _ (q.pair_on pair).1 (eqx.symm ▸ onRim a)
      subst k
      rcases pair with ⟨_,h⟩|⟨_,h⟩ <;> rw [noDrop] at h <;> cases h
  have h₀ := (image 0).isLt
  have h₁ := (image 1).isLt
  have h₂ := (image 2).isLt
  have h₃ := (image 3).isLt
  have ne (a b : Fin 4) (h : a ≠ b) : (image a).val ≠ (image b).val :=
    fun eq => h (inject a b (Fin.ext eq))
  have n01 := ne 0 1 (by decide)
  have n02 := ne 0 2 (by decide)
  have n03 := ne 0 3 (by decide)
  have n12 := ne 1 2 (by decide)
  have n13 := ne 1 3 (by decide)
  have n23 := ne 2 3 (by decide)
  change 4 ≤ (Bulk.vertices F.result (t.kill F q)).length
  omega

end DFlat.Plane.Rotation.Laminar.CellLayout
