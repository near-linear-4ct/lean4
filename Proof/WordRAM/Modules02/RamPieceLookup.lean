import RamPieceLookupInverse

namespace DFlat.Ram.Peel
open GraphMinor.Compute Physical Plane Plane.Rotation Plane.Rotation.Laminar

variable {n e f w : ℕ} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {s : State} {o : Ordered G ds s}

/-- The original graph and bucket data needed for one piece. -/
structure PieceLookup (o : Ordered G ds s) (w : ℕ) where
  cell : Part n ds
  cellMem : cell ∈ o.cells
  representative : Fin (n+1)
  owns : representative ∈ cell.own
  off : offRings G ds representative
  obstructing : ∀ l ∈ ds, G.Obstructing l
  vertexGroups : Buckets.Grouped (ownerKey o) s
  edgeGroups : EdgeGrouped (pieceEdgeKey o) s
  owners : OwnerTables o.tree o.output (ringTable o) o.labels.root s
  endpoints : Endpoints s G
  fit : 2*(n+1)+3*e+5*ds.length+100 < 2^w

def PieceLookup.component (p : PieceLookup o w) : Fin (n+1) := o.labels.root p.representative

def PieceLookup.boundary (p : PieceLookup o w) : List (Plane.Dart e) :=
  p.cell.key.elim [] Subtype.val

noncomputable def PieceLookup.bucket (p : PieceLookup o w) : LookupKind → List ℕ
  | .vertex => (Buckets.bucket (ownerKey o) p.component).map Fin.val
  | .edge => (Buckets.bucket (pieceEdgeKey o) p.component).map Fin.val

noncomputable def PieceLookup.start (p : PieceLookup o w) : LookupKind → ℕ
  | .vertex => Buckets.start (ownerKey o) p.component
  | .edge => Buckets.start (pieceEdgeKey o) p.component

private theorem boundary_short (p : PieceLookup o w) : p.boundary.length ≤ 5 := by
  cases eq : p.cell.key with
  | none => simp [PieceLookup.boundary,eq]
  | some r => simpa [PieceLookup.boundary,eq] using (p.obstructing _ r.property).2.1

private theorem parent_words (p : PieceLookup o w) :
    ∃ code ≤ ds.length, (s.arrs 628)[p.component.val]? = some code ∧
      (code ≠ 0 → (s.arrs 600)[code-1]? = some p.boundary.length) ∧
      (∀ j (hj : j < p.boundary.length), (s.arrs 601)[5*(code-1)+j]? = some (idx p.boundary[j])) ∧
      (0 < p.boundary.length → code ≠ 0) := by
  have names := o.names p.cell p.cellMem p.representative p.owns p.off
  cases key : p.cell.key with
  | none =>
    have root : p.component = o.tree.root := names.1.mpr key
    have noChild (i : Fin ds.length) : o.tree.child i ≠ p.component := by
      rw [root]
      exact o.tree.root_not_child i
    exact ⟨0,Nat.zero_le _,p.owners.noIncoming _ noChild,by simp,
      by simp [PieceLookup.boundary,key],by simp [PieceLookup.boundary,key]⟩
  | some r =>
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp r.property
    let i : Fin ds.length := ⟨j,hj⟩
    have tag : ringAt ds i = r := Subtype.ext eq
    have component : p.component = o.tree.child i := (names.2 i).1.mpr (tag.symm ▸ key)
    have same : p.boundary = ds.get i := by
      simp only [PieceLookup.boundary,key,Option.elim_some]
      exact eq.symm
    refine ⟨i.val+1,i.isLt,?_,?_ ,?_ ,by simp⟩
    · rw [component]
      exact p.owners.incoming i
    · intro _
      simpa only [Nat.add_sub_cancel,same] using o.rings.lengths i
    · intro k hk
      have h : k < (ds.get i).length := hk.trans_le (congrArg List.length same).le
      have atK : p.boundary[k] = (ds.get i)[k] := List.getElem_of_eq same hk
      rw [Nat.add_sub_cancel,atK]
      exact o.rings.darts i ⟨k,h⟩

private structure BucketWords (p : PieceLookup o w) (kind : LookupKind) : Prop where
  count : (s.arrs kind.counts)[p.component.val]? = some (p.bucket kind).length
  beginAt : (s.arrs kind.starts)[p.component.val]? = some (p.start kind)
  item : ∀ j (hj : j < (p.bucket kind).length), (s.arrs kind.items)[p.start kind+j]? = some (p.bucket kind)[j]
  fits : ∀ x ∈ p.bucket kind, x < 2^w
  room : p.start kind+(p.bucket kind).length ≤ (n+1)+e

private theorem bucket_words (p : PieceLookup o w) (kind : LookupKind) : BucketWords p kind := by
  have width := p.fit
  cases kind with
  | vertex =>
    refine ⟨?_ ,p.vertexGroups.starts p.component,?_ ,?_ ,?_⟩
    · simpa [PieceLookup.bucket,LookupKind.counts] using p.vertexGroups.count p.component
    · intro j hj
      have here : j < (Buckets.bucket (ownerKey o) p.component).length := by simpa [PieceLookup.bucket] using hj
      simpa only [PieceLookup.bucket,PieceLookup.start,LookupKind.items,List.getElem_map] using
        p.vertexGroups.item p.component ⟨j,here⟩
    · intro x mem
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
      exact v.isLt.trans (by omega)
    · simp only [PieceLookup.start,PieceLookup.bucket,List.length_map]
      exact (Buckets.bucket_room (ownerKey o) p.component).trans (Nat.le_add_right _ _)
  | edge =>
    refine ⟨?_ ,p.edgeGroups.starts p.component,?_ ,?_ ,?_⟩
    · simpa [PieceLookup.bucket,LookupKind.counts] using p.edgeGroups.count p.component
    · intro j hj
      have here : j < (Buckets.bucket (pieceEdgeKey o) p.component).length := by simpa [PieceLookup.bucket] using hj
      simpa only [PieceLookup.bucket,PieceLookup.start,LookupKind.items,List.getElem_map] using
        p.edgeGroups.item p.component ⟨j,here⟩
    · intro x mem
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
      exact i.isLt.trans (by omega)
    · simp only [PieceLookup.start,PieceLookup.bucket,List.length_map]
      exact (Buckets.bucket_room (pieceEdgeKey o) p.component).trans (Nat.le_add_left _ _)

noncomputable def PieceLookup.view (p : PieceLookup o w) (kind : LookupKind) : LookupView kind G :=
  let code := (parent_words p).choose
  let spec := (parent_words p).choose_spec
  let bucket := bucket_words p kind
  ⟨s,w,p.component,p.start kind,p.bucket kind,code,p.boundary,by
    have limit : code ≤ ds.length := spec.1
    have space := bucket.room
    have width := p.fit
    omega,p.endpoints,bucket.fits,boundary_short p,bucket.count,bucket.beginAt,bucket.item,
    spec.2.1,spec.2.2.1,spec.2.2.2.1,spec.2.2.2.2⟩

theorem PieceLookup.vertex_suffix (p : PieceLookup o w) :
    p.boundary.map (LookupKind.vertex.project G) = (parentRing o.domains p.cell).map Fin.val := by
  cases eq : p.cell.key with
  | none => simp [PieceLookup.boundary,parentRing,eq]
  | some ring => simp [PieceLookup.boundary,parentRing,eq,o.decomposition.boundary,LookupKind.project,Function.comp_def]

theorem PieceLookup.edge_suffix (p : PieceLookup o w) :
    p.boundary.map (LookupKind.edge.project G) = (parentEdges p.cell).map Fin.val := by
  cases eq : p.cell.key <;> simp [PieceLookup.boundary,parentEdges,eq,LookupKind.project,Function.comp_def]

theorem PieceLookup.vertex_items (p : PieceLookup o w) :
    (p.view .vertex).items = (pieceVertices o p.cell p.representative).map Fin.val := by
  change p.bucket .vertex ++ p.boundary.map (LookupKind.vertex.project G) = _
  rw [pieceVertices,List.map_append,p.vertex_suffix]
  rfl

theorem PieceLookup.edge_items (p : PieceLookup o w) :
    (p.view .edge).items = (pieceEdges o p.cell p.representative).map Fin.val := by
  change p.bucket .edge ++ p.boundary.map (LookupKind.edge.project G) = _
  rw [pieceEdges,List.map_append,p.edge_suffix]
  rfl

end DFlat.Ram.Peel
