import RamPieceLookup

/-! A piece lookup remains valid while the output rotation is built in
arrays 636 and above. All its reads address the immutable parent tables. -/

namespace DFlat.Ram.Peel
open GraphMinor.Compute Physical Plane

variable {n e f : ℕ} {G : Rotation n e f} {kind : LookupKind}

def lookupArrays (kind : LookupKind) : List Arr := [36,37,kind.counts,kind.starts,kind.items,628,600,601]

def LookupView.rebase (v : LookupView kind G) (u : State)
    (keep : ∀ a ∈ lookupArrays kind, u.arrs a = v.s.arrs a) (edges : u.regs 37 = v.s.regs 37) :
    LookupView kind G where
  s := u
  w := v.w
  component := v.component
  start := v.start
  bucket := v.bucket
  parentCode := v.parentCode
  boundary := v.boundary
  fit := v.fit
  endpoint := ⟨edges.trans v.endpoint.1,fun a => by
    rw [keep _ (by cases a.2 <;> cases kind <;> decide)]
    exact v.endpoint.2 a⟩
  bucketFit := v.bucketFit
  short := v.short
  count := by
    rw [keep _ (by cases kind <;> decide)]
    exact v.count
  beginAt := by
    rw [keep _ (by cases kind <;> decide)]
    exact v.beginAt
  item j hj := by
    rw [keep _ (by cases kind <;> decide)]
    exact v.item j hj
  incoming := by rw [keep 628 (by cases kind <;> decide)]; exact v.incoming
  ringSize h := by rw [keep 600 (by cases kind <;> decide)]; exact v.ringSize h
  ringDart j hj := by rw [keep 601 (by cases kind <;> decide)]; exact v.ringDart j hj
  boundaryLive := v.boundaryLive

variable {w : ℕ} {ds : List (List (Plane.Dart e))} {s : State} {o : Ordered G ds s}

private theorem from_index (v : LookupView kind G) {k start : ℕ} {bucket suffix : List (Fin k)}
    {word : Option ℕ} {x : Fin k} {i : Fin (bucket ++ suffix).length}
    (sameStart : v.start = start) (sameBucket : v.bucket = bucket.map Fin.val)
    (sameSuffix : v.boundary.map (kind.project G) = suffix.map Fin.val)
    (h : PieceIndex word start bucket suffix x i) :
    ∃ pos, word = some pos ∧ v.InverseCase x.val i.val pos := by
  obtain ⟨_,pos,atPos,inBucket | ⟨outside,a,eq,_,index⟩⟩ := h
  · refine ⟨pos,atPos,.inl ?_⟩
    simpa only [sameStart,sameBucket,List.length_map] using inBucket
  · refine ⟨pos,atPos,.inr ⟨?_,?_⟩⟩
    · simpa only [sameStart,sameBucket,List.length_map] using outside
    · have length : v.boundary.length = suffix.length := by
        simpa only [List.length_map] using congrArg List.length sameSuffix
      let j : Fin v.boundary.length := Fin.cast length.symm a
      have hit := congrArg (fun l : List ℕ => l[a.val]?) sameSuffix
      have lt : a.val < v.boundary.length := j.isLt
      have wordEq : kind.project G (v.boundary.get j) = x.val := by
        simp only [List.getElem?_map,List.getElem?_eq_getElem lt,List.getElem?_eq_getElem a.isLt,
          Option.map_some,Option.some.injEq] at hit
        exact hit.trans (congrArg Fin.val eq)
      refine ⟨j,wordEq,?_⟩
      change i.val = v.bucket.length+a.val
      simpa only [sameBucket,List.length_map] using index

theorem PieceLookup.edge_inverse_data (p : PieceLookup o w) (i : Fin e) :
    ∃ (pos : ℕ) (result : Option ℕ), (s.arrs 634)[i.val]? = some pos ∧ pos < 2^w ∧
      result.elim ((p.view .edge).Miss i.val pos) (fun j => (p.view .edge).InverseCase i.val j pos) ∧
      ((∃ j : Fin (pieceEdges o p.cell p.representative).length,
          result = some j.val ∧ (pieceEdges o p.cell p.representative).get j = i) ∨
        (result = none ∧ i ∉ pieceEdges o p.cell p.representative)) := by
  obtain ⟨pos,absolute,_,lo,hi⟩ := p.edgeGroups.locate i
  have fit := p.fit
  have posFit : pos.val < 2^w := pos.isLt.trans (by omega)
  by_cases member : i ∈ pieceEdges o p.cell p.representative
  · obtain ⟨j,h⟩ := piece_edge_inverse o p.obstructing p.cell p.representative p.edgeGroups member
    obtain ⟨p',read,data⟩ := from_index (p.view .edge) rfl rfl p.edge_suffix h
    have eq := Option.some.inj (absolute.symm.trans read)
    exact ⟨pos.val,some j.val,absolute,posFit,eq.symm ▸ data,.inl ⟨j,rfl,h.1⟩⟩
  · have noKey : pieceEdgeKey o i ≠ p.component := by
      intro eq
      apply member
      exact List.mem_append_left _ (by simp [Buckets.bucket,eq,PieceLookup.component])
    have outside := Buckets.bucket_disjoint noKey lo hi
    refine ⟨pos.val,none,absolute,posFit, ⟨?_,?_⟩,.inr ⟨rfl,member⟩⟩
    · simpa only [PieceLookup.view,PieceLookup.start,PieceLookup.bucket,List.length_map] using outside
    intro j bad
    have word : i.val ∈ p.boundary.map (LookupKind.edge.project G) := by
      rw [← bad]
      exact List.mem_map_of_mem (p.boundary.get_mem j)
    rw [p.edge_suffix] at word
    obtain ⟨a,hit,eq⟩ := List.mem_map.mp word
    exact member (List.mem_append_right _ (Fin.ext eq ▸ hit))

theorem PieceLookup.vertex_inverse_data (p : PieceLookup o w) {x : Fin (n+1)}
    (member : x ∈ pieceVertices o p.cell p.representative) :
    ∃ (pos : ℕ) (j : Fin (pieceVertices o p.cell p.representative).length),
      (s.arrs 623)[x.val]? = some pos ∧ pos < 2^w ∧
        (p.view .vertex).InverseCase x.val j.val pos ∧ (pieceVertices o p.cell p.representative).get j = x := by
  obtain ⟨pos,absolute,_,_,_⟩ := p.vertexGroups.locate x
  have fit := p.fit
  have posFit : pos.val < 2^w := pos.isLt.trans (by omega)
  obtain ⟨j,h⟩ := piece_vertex_inverse o p.obstructing p.cell p.representative p.vertexGroups member
  obtain ⟨p',read,data⟩ := from_index (p.view .vertex) rfl rfl p.vertex_suffix h
  have eq := Option.some.inj (absolute.symm.trans read)
  exact ⟨pos.val,j,absolute,posFit,eq.symm ▸ data,h.1⟩

end DFlat.Ram.Peel
