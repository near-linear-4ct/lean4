import RamGroupEdges
import RamGroupOwners
import DFlat.Plane.CellMapSeek

/-! A piece uses the edges of its own bucket and the boundary edges
of its parent ring. The boundary suffix has at most five entries. -/

namespace DFlat.Ram.Peel
open GraphMinor.Compute Plane Plane.Rotation Plane.Rotation.Laminar
open Recurrence.Tree

variable {n e f : ℕ} {G : Rotation n e f} {ds : List (List (Plane.Dart e))} {s t : State}

noncomputable def pieceEdgeKey (o : Ordered G ds s) : Fin e → Fin (n+1) :=
  edgeKey G (offRings G ds) (ownerKey o)

def parentEdges (c : Part n ds) : List (Fin e) :=
  match c.key with
  | none => []
  | some r => r.val.map Prod.fst

noncomputable def pieceEdges (o : Ordered G ds s) (c : Part n ds) (z : Fin (n+1)) : List (Fin e) :=
  Buckets.bucket (pieceEdgeKey o) (o.labels.root z) ++ parentEdges c

noncomputable def pieceVertices (o : Ordered G ds s) (c : Part n ds) (z : Fin (n+1)) :
    List (Fin (n+1)) :=
  Buckets.bucket (ownerKey o) (o.labels.root z) ++ parentRing o.domains c

theorem parent_edges_le (obs : ∀ l ∈ ds, G.Obstructing l) (c : Part n ds) :
    (parentEdges c).length ≤ 5 := by
  cases key : c.key with
  | none => simp [parentEdges,key]
  | some r => simpa [parentEdges,key] using (obs r.val r.property).2.1

theorem parent_vertices_le (o : Ordered G ds s) (obs : ∀ l ∈ ds, G.Obstructing l) (c : Part n ds) :
    (parentRing o.domains c).length ≤ 5 := by
  cases key : c.key with
  | none => simp [parentRing,key]
  | some r =>
    simpa [parentRing,key,o.decomposition.boundary] using (obs r.val r.property).2.1

private theorem mem_edge_ids (l : List (Plane.Dart e)) (i : Fin e) :
    i ∈ l.map Prod.fst ↔ (i,false) ∈ l ∨ Plane.rev (i,false) ∈ l := by
  constructor
  · intro h
    obtain ⟨⟨j,b⟩,mem,eq⟩ := List.mem_map.mp h
    change j = i at eq
    subst j
    cases b
    · exact .inl mem
    · exact .inr mem
  · rintro (h|h)
    · exact List.mem_map.mpr ⟨(i,false),h,rfl⟩
    · exact List.mem_map.mpr ⟨Plane.rev (i,false),h,rfl⟩

theorem mem_parent_edges (c : Part n ds) (i : Fin e) :
    i ∈ parentEdges c ↔ ∃ r, c.key = some r ∧ ((i,false) ∈ r.val ∨ Plane.rev (i,false) ∈ r.val) := by
  cases key : c.key with
  | none => simp [parentEdges,key]
  | some r => simp [parentEdges,key,mem_edge_ids]

private theorem ring_ends {a : Plane.Dart e} {l : List (Plane.Dart e)}
    (cy : G.Cycle l) (on : a ∈ l ∨ Plane.rev a ∈ l) :
    G.tail a ∈ l.map G.tail ∧ G.head a ∈ l.map G.tail := by
  rcases on with yes | yes
  · exact ⟨List.mem_map_of_mem yes,cy.head_on yes⟩
  · exact ⟨by simpa only [Rotation.head,rev_rev] using cy.head_on yes,List.mem_map_of_mem yes⟩

private theorem ring_of_marked {x : Fin (n+1)} (marked : ¬ offRings G ds x) :
    ∃ r : Label ds, x ∈ r.val.map G.tail := by
  classical
  by_contra no
  exact marked (fun l hl hx => no ⟨⟨l,hl⟩,hx⟩)

private theorem own_ring_iff (o : Ordered G ds s) {c : Part n ds} (hc : c ∈ o.cells)
    {x : Fin (n+1)} {r : Label ds} (hx : x ∈ r.val.map G.tail) :
    x ∈ c.own ↔ r ∈ c.kids := by
  have border : x ∈ o.domains.border r := by rwa [o.decomposition.boundary]
  refine ⟨?_, fun h => o.decomposition.parent_owns_ring hc h border⟩
  intro own
  have occurs : r ∈ o.cells.flatMap Cell.kids :=
    o.decomposition.children.mem_iff.mpr (List.mem_attach _ _)
  obtain ⟨p,hp,kid⟩ := List.mem_flatMap.mp occurs
  have owner := o.decomposition.parent_owns_ring hp kid border
  exact (o.decomposition.unique_own hc hp own owner).symm ▸ kid

private theorem parent_edge_not_key (o : Ordered G ds s) (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (c : Part n ds) (hc : c ∈ o.cells) (z : Fin (n+1)) (hz : z ∈ c.own)
    (offZ : offRings G ds z) {i : Fin e} (boundary : i ∈ parentEdges c) :
    pieceEdgeKey o i ≠ o.labels.root z := by
  obtain ⟨r,key,on⟩ := (mem_parent_edges c i).mp boundary
  obtain ⟨hx,hy⟩ := ring_ends (obs r.val r.property).1 on
  have notOff : ¬ offRings G ds (G.tail (i,false)) := fun h => h _ r.property hx
  have choice : pieceEdgeKey o i = ownerKey o (G.tail (i,true)) := ite_eq_right notOff
  have parent : G.tail (i,true) ∈ parentRing o.domains c := by
    apply mem_parentRing.mpr
    refine ⟨r,key,?_⟩
    rw [o.decomposition.boundary]
    exact hy
  intro same
  have own := (owner_cell o tri obs free apart (ringTable o) (ringTable_spec o) c hc z hz offZ _).mp
    (choice.symm.trans same)
  have disjoint := (List.nodup_append.mp (o.decomposition.piece_nodup hc)).2.2
  exact disjoint _ own _ parent rfl

theorem piece_edges_cover (o : Ordered G ds s) (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (c : Part n ds) (hc : c ∈ o.cells) (z : Fin (n+1)) (hz : z ∈ c.own)
    (offZ : offRings G ds z) (i : Fin e) :
    i ∈ pieceEdges o c z ↔ Covers G o.domains c (i,false) := by
  classical
  let cuts (r : Label ds) := make tri (obs _ r.property) (free _ r.property) (o.decomposition.off _ r.property)
  let a : Plane.Dart e := (i,false)
  let x := G.tail a
  let y := G.head a
  have edge : G.H x y := ⟨a,rfl,rfl⟩
  have own (v : Fin (n+1)) : ownerKey o v = o.labels.root z ↔ v ∈ c.own :=
    owner_cell o tri obs free apart (ringTable o) (ringTable_spec o) c hc z hz offZ v
  have ownOff {v b : Fin (n+1)} (offV : offRings G ds v) (edge : G.H v b) :
      (v ∈ piece o.domains c ∧ b ∈ piece o.domains c) ↔ ownerKey o v = o.labels.root z := by
    refine ⟨fun h => (own v).mpr ((o.decomposition.own_iff_piece_off offV).mpr h.1),?_⟩
    intro eq
    have mem : v ∈ piece o.domains c := own_subset_piece ((own v).mp eq)
    exact ⟨mem,o.decomposition.piece_neighbor tri cuts apart hc mem offV edge⟩
  have mem : i ∈ Buckets.bucket (pieceEdgeKey o) (o.labels.root z) ↔
      pieceEdgeKey o i = o.labels.root z := by simp [Buckets.bucket]
  rw [pieceEdges,List.mem_append,mem]
  change (pieceEdgeKey o i = o.labels.root z ∨ i ∈ parentEdges c) ↔
    (x ∈ piece o.domains c ∧ y ∈ piece o.domains c)
  have parentOn (h : i ∈ parentEdges c) :
      ∃ r : Label ds, x ∈ r.val.map G.tail ∧ y ∈ r.val.map G.tail := by
    obtain ⟨r,_,on⟩ := (mem_parent_edges c i).mp h
    exact ⟨r,ring_ends (obs _ r.property).1 on⟩
  by_cases offX : offRings G ds x
  · have noParent : i ∉ parentEdges c := fun h =>
      let ⟨r,hx,_⟩ := parentOn h
      offX _ r.property hx
    rw [or_iff_left noParent, show pieceEdgeKey o i = ownerKey o x from ite_eq_left offX]
    exact (ownOff offX edge).symm
  · by_cases offY : offRings G ds y
    · have noParent : i ∉ parentEdges c := fun h =>
        let ⟨r,_,hy⟩ := parentOn h
        offY _ r.property hy
      rw [or_iff_left noParent, show pieceEdgeKey o i = ownerKey o y from ite_eq_right offX, and_comm]
      exact (ownOff offY (reverse_adj edge)).symm
    · obtain ⟨r,hx⟩ := ring_of_marked offX
      obtain ⟨q,hy⟩ := ring_of_marked offY
      have same : r = q := by
        by_contra ne
        exact labels_no_edge apart ne hx hy edge
      subst q
      have on : a ∈ r.val ∨ Plane.rev a ∈ r.val := free _ r.property a hx hy
      have parent : i ∈ parentEdges c ↔ c.key = some r := by
        refine ⟨?_,fun eq => (mem_parent_edges c i).mpr ⟨r,eq,on⟩⟩
        intro ih
        obtain ⟨q,key,onQ⟩ := (mem_parent_edges c i).mp ih
        have eq : r = q := by
          by_contra ne
          exact labels_disjoint apart ne _ hx (ring_ends (obs _ q.property).1 onQ).1
        rwa [eq]
      have key : pieceEdgeKey o i = o.labels.root z ↔ r ∈ c.kids :=
        (show pieceEdgeKey o i = ownerKey o y from ite_eq_right offX) ▸
          ((own y).trans (own_ring_iff o hc hy))
      rw [key,parent,or_comm]
      exact (o.decomposition.ring_edge_pieces cuts apart on hc).symm

theorem piece_edges_nodup (o : Ordered G ds s) (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (c : Part n ds) (hc : c ∈ o.cells) (z : Fin (n+1)) (hz : z ∈ c.own)
    (offZ : offRings G ds z) : (pieceEdges o c z).Nodup := by
  rw [pieceEdges, List.nodup_append]
  refine ⟨(List.nodup_finRange _).filter _, ?_, ?_⟩
  · cases h : c.key with
    | none => simp [parentEdges,h]
    | some r => simpa [parentEdges,h] using Plane.Rotation.Sides.cycle_nodup (obs _ r.property).1
  · intro i inBucket j inParent same
    subst j
    have h : pieceEdgeKey o i = o.labels.root z := by simpa [Buckets.bucket] using inBucket
    exact parent_edge_not_key o tri obs free apart c hc z hz offZ inParent h

theorem piece_edges_induced (o : Ordered G ds s) (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (c : Part n ds) (hc : c ∈ o.cells) (z : Fin (n+1)) (hz : z ∈ c.own)
    (offZ : offRings G ds z) {k : ℕ} {vertex : Fin (k+1) → Fin (n+1)}
    (image : ∀ x, x ∈ piece o.domains c ↔ ∃ j, vertex j = x) (i : Fin e) :
    i ∈ pieceEdges o c z ↔ G.inducedEdges vertex i :=
  (piece_edges_cover o tri obs free apart c hc z hz offZ i).trans (induced_piece_iff image (i,false)).symm

open Classical in
theorem piece_edges_perm (o : Ordered G ds s) (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (c : Part n ds) (hc : c ∈ o.cells) (z : Fin (n+1)) (hz : z ∈ c.own)
    (offZ : offRings G ds z) {k : ℕ} {vertex : Fin (k+1) → Fin (n+1)}
    (image : ∀ x, x ∈ piece o.domains c ↔ ∃ j, vertex j = x) :
    (pieceEdges o c z).Perm ((List.finRange e).filter fun i => decide (G.inducedEdges vertex i)) := by
  apply (List.perm_ext_iff_of_nodup (piece_edges_nodup o tri obs free apart c hc z hz offZ)
    ((List.nodup_finRange _).filter _)).mpr
  intro i
  simpa using piece_edges_induced o tri obs free apart c hc z hz offZ image i

theorem piece_vertices_perm (o : Ordered G ds s) (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (c : Part n ds) (hc : c ∈ o.cells) (z : Fin (n+1)) (hz : z ∈ c.own)
    (offZ : offRings G ds z) : (pieceVertices o c z).Perm (piece o.domains c) :=
  (cell_bucket o tri obs free apart c hc z hz offZ).append_right (parentRing o.domains c)

theorem piece_vertices_nodup (o : Ordered G ds s) (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (c : Part n ds) (hc : c ∈ o.cells) (z : Fin (n+1)) (hz : z ∈ c.own)
    (offZ : offRings G ds z) : (pieceVertices o c z).Nodup :=
  (piece_vertices_perm o tri obs free apart c hc z hz offZ).nodup_iff.mpr (o.decomposition.piece_nodup hc)

theorem piece_vertices_image (o : Ordered G ds s) (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (c : Part n ds) (hc : c ∈ o.cells) (z : Fin (n+1)) (hz : z ∈ c.own)
    (offZ : offRings G ds z) (x : Fin (n+1)) :
    x ∈ piece o.domains c ↔ ∃ i : Fin (pieceVertices o c z).length, (pieceVertices o c z).get i = x := by
  rw [← (piece_vertices_perm o tri obs free apart c hc z hz offZ).mem_iff]
  exact ⟨fun h => by obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp h; exact ⟨⟨i,hi⟩,eq⟩,
    fun ⟨i,eq⟩ => eq ▸ List.get_mem _ i⟩

/-- An inverse word in the current bucket interval yields a local prefix
index by subtraction. Otherwise the local index is in the short suffix. -/
def PieceIndex {k : ℕ} (word : Option ℕ) (start : ℕ) (bucket suffix : List (Fin k))
    (i : Fin k) (j : Fin (bucket ++ suffix).length) : Prop :=
  (bucket ++ suffix).get j = i ∧ ∃ pos, word = some pos ∧
    ((start ≤ pos ∧ pos < start+bucket.length ∧ j.val = pos-start) ∨
      (¬ (start ≤ pos ∧ pos < start+bucket.length) ∧
        ∃ a : Fin suffix.length, suffix.get a = i ∧ a.val < 5 ∧ j.val = bucket.length+a.val))

theorem PieceIndex.unique {k : ℕ} {word : Option ℕ} {start : ℕ} {bucket suffix : List (Fin k)}
    {i : Fin k} {j l : Fin (bucket ++ suffix).length} (nd : (bucket ++ suffix).Nodup)
    (a : PieceIndex word start bucket suffix i j) (b : PieceIndex word start bucket suffix i l) :
    j = l :=
  nd.get_inj_iff.mp (a.1.trans b.1.symm)

theorem bucket_suffix_inverse {N k : ℕ} {key : Fin k → Fin N}
    (grouped : Buckets.Grouped key t) (x : Fin N) (suffix : List (Fin k)) (small : suffix.length ≤ 5)
    {i : Fin k} (mem : i ∈ Buckets.bucket key x ++ suffix) :
    ∃ j, PieceIndex ((t.arrs 623)[i.val]?) (Buckets.start key x) (Buckets.bucket key x) suffix i j := by
  let bucket := Buckets.bucket key x
  let start := Buckets.start key x
  have inBucket : i ∈ bucket ↔ key i = x := by simp [bucket,Buckets.bucket]
  by_cases own : key i = x
  · obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp (inBucket.mpr own)
    let a : Fin (bucket ++ suffix).length := ⟨j, by simp; omega⟩
    have found := grouped.inverse x ⟨j,hj⟩
    change (t.arrs 623)[bucket[j].val]? = some (start+j) at found
    rw [eq] at found
    refine ⟨a,?_,start+j,found,.inl ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hj _,?_⟩⟩
    · change getElem (bucket ++ suffix) j a.isLt = i
      rwa [List.getElem_append_left hj]
    · exact (Nat.add_sub_cancel_left start j).symm
  · have fallback : i ∈ suffix := (List.mem_append.mp mem).resolve_left (fun h => own (inBucket.mp h))
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp fallback
    let a : Fin (bucket ++ suffix).length := ⟨bucket.length+j, by simp [hj]⟩
    obtain ⟨pos,read,_,lo,hi⟩ := grouped.locate i
    have outside := Buckets.bucket_disjoint own lo hi
    refine ⟨a,?_,pos.val,read,.inr ⟨outside,⟨j,hj⟩,eq,hj.trans_le small,rfl⟩⟩
    change getElem (bucket ++ suffix) (bucket.length+j) a.isLt = i
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simpa only [Nat.add_sub_cancel_left] using eq

theorem piece_edge_inverse (o : Ordered G ds s) (obs : ∀ l ∈ ds, G.Obstructing l)
    (c : Part n ds) (z : Fin (n+1)) (grouped : EdgeGrouped (pieceEdgeKey o) t)
    {i : Fin e} (mem : i ∈ pieceEdges o c z) :
    ∃ j, PieceIndex ((t.arrs 634)[i.val]?) (Buckets.start (pieceEdgeKey o) (o.labels.root z))
      (Buckets.bucket (pieceEdgeKey o) (o.labels.root z)) (parentEdges c) i j :=
  bucket_suffix_inverse (t := edgeBucketView t) grouped (o.labels.root z) (parentEdges c)
    (parent_edges_le obs c) mem

theorem piece_vertex_inverse (o : Ordered G ds s) (obs : ∀ l ∈ ds, G.Obstructing l)
    (c : Part n ds) (z : Fin (n+1)) (grouped : Buckets.Grouped (ownerKey o) t)
    {x : Fin (n+1)} (mem : x ∈ pieceVertices o c z) :
    ∃ j, PieceIndex ((t.arrs 623)[x.val]?) (Buckets.start (ownerKey o) (o.labels.root z))
      (Buckets.bucket (ownerKey o) (o.labels.root z)) (parentRing o.domains c) x j :=
  bucket_suffix_inverse grouped (o.labels.root z) (parentRing o.domains c)
    (parent_vertices_le o obs c) mem

end DFlat.Ram.Peel
