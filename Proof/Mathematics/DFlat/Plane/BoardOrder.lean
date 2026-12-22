import DFlat.Plane.BoardAssemble

/-! Number a filled board by retaining the input labels and appending new
labels in the order in which the nontriangular faces are supplied. -/
namespace DFlat.Plane.Tile.Board

variable {n e f : Nat} {G : Rotation n e f} (B : Board G)

structure Ordering where
  rings : List (J f)
  distinct : rings.Nodup
  covered : ∀ j, B.kind j ≠ 0 → j ∈ rings

def moreVertices (j : J f) : List (V n f) :=
  if hub (B.kind j) then [Sum.inr j] else []

def moreEdges (j : J f) : List (E e f) :=
  (List.range (added (B.kind j))).map fun i => Sum.inr (j,i)

def vertexPrefix (rings : List (J f)) : List (V n f) :=
  (List.finRange (n+1)).map Sum.inl ++ rings.flatMap B.moreVertices

def edgePrefix (rings : List (J f)) : List (E e f) :=
  (List.finRange e).map Sum.inl ++ rings.flatMap B.moreEdges

theorem vertexPrefix_append (l r : List (J f)) :
    B.vertexPrefix (l++r) = B.vertexPrefix l ++ r.flatMap B.moreVertices := by
  simp [vertexPrefix,List.append_assoc]

theorem edgePrefix_append (l r : List (J f)) :
    B.edgePrefix (l++r) = B.edgePrefix l ++ r.flatMap B.moreEdges := by
  simp [edgePrefix,List.append_assoc]

@[simp] theorem moreEdges_length (j : J f) :
    (B.moreEdges j).length = added (B.kind j) := by simp [moreEdges]

@[simp] theorem moreVertices_length (j : J f) :
    (B.moreVertices j).length = (hub (B.kind j)).toNat := by
  cases h : hub (B.kind j) <;> simp [moreVertices,h]

private theorem nodup_blocks {α β : Type} (decode : β → Option α) (block : α → List β)
    (localNodup : ∀ a, (block a).Nodup)
    (tagged : ∀ a b, b ∈ block a → decode b = some a)
    {l : List α} (nd : l.Nodup) :
    (l.flatMap block).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons j js ih =>
    rw [List.nodup_cons] at nd
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨localNodup _,ih nd.2,?_⟩
    rintro a ha b hb rfl
    obtain ⟨k,hk,mem⟩ := List.mem_flatMap.mp hb
    have eq := (tagged _ _ ha).symm.trans (tagged _ _ mem)
    exact nd.1 ((Option.some.inj eq).symm ▸ hk)

private theorem mem_moreVertices (j : J f) (v : V n f) :
    v ∈ B.moreVertices j ↔ v = Sum.inr j ∧ hub (B.kind j) = true := by
  cases h : hub (B.kind j) <;> simp [moreVertices,h]

private theorem mem_moreEdges (j : J f) (a : E e f) :
    a ∈ B.moreEdges j ↔ ∃ i < added (B.kind j), a = Sum.inr (j,i) := by
  simp [moreEdges,eq_comm]

theorem vertex_order (o : B.Ordering) : (B.vertexPrefix o.rings).Perm B.vertices := by
  apply (List.perm_ext_iff_of_nodup _ B.vertices_nodup).mpr
  · intro x
    cases x with
    | inl i => simp [vertexPrefix,vertices]
    | inr j =>
      simp only [vertexPrefix,List.mem_append,List.mem_map,Sum.inl_ne_inr,and_false,
        exists_false,false_or,List.mem_flatMap,B.mem_moreVertices,Sum.inr.injEq,B.inr_mem_vertices]
      exact ⟨fun ⟨_,_,rfl,h⟩ => h,
        fun h => ⟨j,o.covered j (fun eq => by simp [eq,hub] at h),rfl,h⟩⟩
  · rw [vertexPrefix,List.nodup_append]
    refine ⟨List.pairwise_map.mpr ((List.nodup_finRange _).imp
      (fun h eq => h (Sum.inl.inj eq))),?_,?_⟩
    · apply nodup_blocks (fun a => a.elim (fun _ => none) some) _ ?_ ?_ o.distinct
      · intro j
        cases h : hub (B.kind j) <;> simp [moreVertices,h]
      · intro j a mem
        rw [(B.mem_moreVertices _ _).mp mem |>.1]
        rfl
    · rintro a ha b hb rfl
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨j,_,h⟩ := List.mem_flatMap.mp hb
      exact Sum.inl_ne_inr ((B.mem_moreVertices _ _).mp h).1

theorem edge_order (o : B.Ordering) : (B.edgePrefix o.rings).Perm B.edges := by
  apply (List.perm_ext_iff_of_nodup _ B.edges_nodup).mpr
  · intro x
    cases x with
    | inl i => simp [edgePrefix,valid]
    | inr p =>
      rcases p with ⟨j,i⟩
      simp only [edgePrefix,List.mem_append,List.mem_map,Sum.inl_ne_inr,and_false,
        exists_false,false_or,List.mem_flatMap,B.mem_moreEdges,Sum.inr.injEq,
        Prod.mk.injEq,B.mem_edges,valid]
      refine ⟨?_,fun h => ⟨j,o.covered j (fun eq => by simp [eq,added,hub,rim] at h),
        i,h,rfl,rfl⟩⟩
      rintro ⟨k,_,l,hl,rfl,rfl⟩
      exact hl
  · rw [edgePrefix,List.nodup_append]
    refine ⟨List.pairwise_map.mpr ((List.nodup_finRange _).imp
      (fun h eq => h (Sum.inl.inj eq))),?_,?_⟩
    · apply nodup_blocks (fun a => a.elim (fun _ => none) (fun p => some p.1))
        _ ?_ ?_ o.distinct
      · intro j
        apply List.pairwise_map.mpr
        exact List.nodup_range.imp fun h eq => h (congrArg Prod.snd (Sum.inr.inj eq))
      · intro j a mem
        obtain ⟨i,_,rfl⟩ := (B.mem_moreEdges _ _).mp mem
        rfl
    · rintro a ha b hb rfl
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨j,_,h⟩ := List.mem_flatMap.mp hb
      obtain ⟨i,_,eq⟩ := (B.mem_moreEdges _ _).mp h
      exact Sum.inl_ne_inr eq

private def castIndex {α : Type} {l r : List α} {m : Nat} (p : l.Perm r)
    (a : Cut.Index l m) : Cut.Index r m where
  read := a.read
  key := a.key
  valid i := p.mem_iff.mp (a.valid i)
  key_read := a.key_read
  read_key _ hi := a.read_key _ (p.mem_iff.mpr hi)

private theorem index_get {α : Type} {l : List α} {m : Nat}
    (nd : l.Nodup) (len : l.length = m) (pos : 0 < m) (i : Fin m) :
    l[i.val]? = some ((Cut.index nd len pos).read i) := by
  subst m
  exact List.getElem?_eq_getElem i.isLt

structure OrderedFilling (o : B.Ordering) extends B.Filling where
  vertexRead : ∀ i, (B.vertexPrefix o.rings)[i.val]? = some (vi.read i)
  edgeRead : ∀ i, (B.edgePrefix o.rings)[i.val]? = some (ei.read i)

/-- The face labels may use any order as only the vertex and dart labels
are needed by the physical rotation. -/
noncomputable def finish_ordered (o : B.Ordering) (simple : G.Simple)
    (sphere : G.Spherical) (size : 4 ≤ n+1) : B.OrderedFilling o := by
  have nv : n+1 ≤ B.vertices.length := by
    simp only [vertices,List.length_append,List.length_map,List.length_finRange]
    omega
  have ne : 0 < B.edges.length := by
    obtain ⟨d,_⟩ := G.hasFace 0
    exact List.length_pos_of_mem ((B.mem_edges (.inl d.1)).mpr trivial)
  have nf : 0 < B.faces.length :=
    List.length_pos_of_mem ((B.mem_faces 0 0).mpr (counts _).2.2.2.1)
  let vp := B.vertex_order o
  let ep := B.edge_order o
  let v := castIndex vp (Cut.index (vp.nodup_iff.mpr B.vertices_nodup)
    (n:=B.vertices.length-1+1) (by have := vp.length_eq; omega) (by omega))
  let w := castIndex ep (Cut.index (ep.nodup_iff.mpr B.edges_nodup) ep.length_eq ne)
  let r := Cut.index B.faces_nodup (n:=B.faces.length-1+1) (by omega) (by omega)
  let T := B.chart simple
  let R := Cut.number T v w r
  have sp : R.Spherical := by
    have := B.euler sphere
    unfold Rotation.Spherical; omega
  refine ⟨⟨R,v,w,r,Cut.number_tri T v w r (by omega) sp,Cut.adjacent T v w,
    Cut.read_tail T v w,Cut.read_step T w,Cut.read_face T w r⟩,?_,?_⟩
  · exact index_get _ _ _
  · exact index_get _ _ _

end DFlat.Plane.Tile.Board
