import RamTreeOrder
import RamOwner
import DFlat.Plane.CellGraph

/-! The parent side owns a ring, while an off-ring vertex is owned by
its component. The RAM's owner label is therefore a name for its cell. -/

namespace DFlat.Ram.Peel
open GraphMinor.Compute Plane Plane.Rotation Plane.Rotation.Laminar
open Recurrence.Tree

variable {n m f : ℕ} {G : Rotation n m f} {ds : List (List (Plane.Dart m))} {s : State}

private theorem ring_unique (v : Ordered G ds s) {x : Fin (n+1)} {i j : Fin ds.length}
    (hi : x ∈ (ds.get i).map G.tail) (hj : x ∈ (ds.get j).map G.tail) : i = j := by
  have a := (v.rings.member i x).mpr hi
  have b := (v.rings.member j x).mpr hj
  exact Fin.ext (Nat.add_right_cancel (Option.some.inj (a.symm.trans b)))

/-- Read the unique ring membership witnessed by the membership table. -/
noncomputable def ringTable (_v : Ordered G ds s) (x : Fin (n+1)) : Option (Fin ds.length) :=
  if h : ∃ i : Fin ds.length, x ∈ (ds.get i).map G.tail then some (Classical.choose h)
  else none

theorem ringTable_spec (v : Ordered G ds s) (x : Fin (n+1)) (i : Fin ds.length) :
    ringTable v x = some i ↔ x ∈ (ds.get i).map G.tail := by
  unfold ringTable
  split
  next found =>
    have chosen := Classical.choose_spec found
    exact ⟨fun h => (Option.some.inj h) ▸ chosen,
      fun hx => congrArg some (ring_unique v chosen hx)⟩
  next absent =>
    exact ⟨by simp, fun hx => False.elim (absent ⟨i,hx⟩)⟩

theorem ringTable_words (v : Ordered G ds s) (x : Fin (n+1)) :
    (s.arrs 602)[x.val]? = some ((ringTable v x).elim 0 (fun i => i.val+1)) := by
  cases h : ringTable v x with
  | none =>
    exact v.rings.outside x (fun i mem => by
      have := (ringTable_spec v x i).mpr mem
      rw [h] at this
      contradiction)
  | some i => exact (v.rings.member i x).mpr ((ringTable_spec v x i).mp h)

theorem exists_ring_table (v : Ordered G ds s) :
    ∃ table : Fin (n+1) → Option (Fin ds.length),
      (∀ x i, table x = some i ↔ x ∈ (ds.get i).map G.tail) ∧
      ∀ x, (s.arrs 602)[x.val]? = some ((table x).elim 0 (fun i => i.val+1)) :=
  ⟨ringTable v,ringTable_spec v,ringTable_words v⟩

theorem owner_cell (v : Ordered G ds s) (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (table : Fin (n+1) → Option (Fin ds.length))
    (table_spec : ∀ x i, table x = some i ↔ x ∈ (ds.get i).map G.tail)
    (c : Part n ds) (hc : c ∈ v.cells) (z : Fin (n+1)) (hz : z ∈ c.own)
    (offZ : offRings G ds z) (x : Fin (n+1)) :
    owner v.tree table v.labels.root x = v.labels.root z ↔ x ∈ c.own := by
  cases atX : table x with
  | none =>
    have offX : offRings G ds x := by
      intro l hl mem
      obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hl
      let i : Fin ds.length := ⟨j,hj⟩
      have hit : x ∈ (ds.get i).map G.tail := by
        change x ∈ ds[j].map G.tail
        rwa [eq]
      have someI := (table_spec x i).mpr hit
      rw [atX] at someI
      contradiction
    have comp := v.decomposition.cell_iff_component tri obs free apart hc hz offZ (v := x)
    have label := v.labels.component z x offZ offX
    rw [owner,atX]
    change v.labels.root x = v.labels.root z ↔ x ∈ c.own
    exact ⟨fun same => (comp.mpr (label.mp same.symm)).1,
      fun mem => (label.mpr (comp.mp ⟨mem,offX⟩)).symm⟩
  | some i =>
    let tag := ringAt ds i
    have boundary : x ∈ v.domains.border tag := by
      rw [v.decomposition.boundary]
      exact (table_spec x i).mp atX
    have named := ((v.names c hc z hz offZ).2 i).2
    rw [owner,atX]
    change v.tree.parent i = v.labels.root z ↔ x ∈ c.own
    constructor
    · intro eq
      exact v.decomposition.parent_owns_ring hc (named.mp eq.symm) boundary
    · intro hx
      have appears : tag ∈ v.cells.flatMap Cell.kids :=
        v.decomposition.children.mem_iff.mpr (List.mem_attach _ _)
      obtain ⟨d,hd,kid⟩ := List.mem_flatMap.mp appears
      have owns := v.decomposition.parent_owns_ring hd kid boundary
      have eq := v.decomposition.unique_own hc hd hx owns
      exact (named.mpr (eq.symm ▸ kid)).symm

end DFlat.Ram.Peel
