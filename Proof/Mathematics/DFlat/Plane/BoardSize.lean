import DFlat.Plane.BoardMap

/-! Enumerate the vertices, edges, and triangular faces of a filled board. -/

namespace DFlat.Plane.Tile.Board

variable {n e f : Nat} {G : Rotation n e f} (B : Board G)

def vertices : List (V n f) :=
  (List.finRange (n+1)).map Sum.inl ++ ((List.finRange (f+1)).filter fun j => hub (B.kind j)).map Sum.inr

def edges : List (E e f) :=
  (List.finRange e).map Sum.inl ++ (List.finRange (f+1)).flatMap
    (fun j => (List.range (added (B.kind j))).map (fun i => Sum.inr (j,i)))

def faces : List (J f × Nat) :=
  (List.finRange (f+1)).flatMap fun j => (List.range (triangles (B.kind j))).map (fun i => (j,i))

private def slots (limit : J f → Nat) : List (J f × Nat) :=
  (List.finRange (f+1)).flatMap fun j => (List.range (limit j)).map fun i => (j,i)

private theorem nodup_map {α β : Type} (fn : α → β) (inj : ∀ {a b}, fn a = fn b → a = b)
    {xs : List α} (nd : xs.Nodup) : (xs.map fn).Nodup :=
  List.pairwise_map.mpr (nd.imp fun different same => different (inj same))

private theorem slots_nodup (limit : J f → Nat) : (slots limit).Nodup := by
  have distinct (js : List (J f)) (nd : js.Nodup) :
      (js.flatMap fun j => (List.range (limit j)).map fun i => (j,i)).Nodup := by
    induction js with
    | nil => exact List.nodup_nil
    | cons j js ih =>
      rw [List.nodup_cons] at nd
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨nodup_map (fun i => (j,i)) (fun h => congrArg Prod.snd h) List.nodup_range,ih nd.2,?_⟩
      intro p hp q hq same
      subst q
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
      obtain ⟨k,hk,member⟩ := List.mem_flatMap.mp hq
      obtain ⟨l,_,eq⟩ := List.mem_map.mp member
      have same : k = j := congrArg Prod.fst eq
      exact nd.1 (same ▸ hk)
  exact distinct _ (List.nodup_finRange _)

private theorem mem_slots (limit : J f → Nat) (j : J f) (i : Nat) : (j,i) ∈ slots limit ↔ i < limit j := by
  simp [slots,List.mem_flatMap,List.mem_map]

private theorem edges_slots : B.edges =
    (List.finRange e).map Sum.inl ++ (slots (fun j => added (B.kind j))).map Sum.inr := by
  simp only [edges,slots,List.map_flatMap,List.map_map,Function.comp_def]

theorem vertices_nodup : B.vertices.Nodup := by
  rw [vertices,List.nodup_append]
  refine ⟨nodup_map Sum.inl Sum.inl.inj (List.nodup_finRange _),
    nodup_map Sum.inr Sum.inr.inj ((List.nodup_finRange _).filter _),?_⟩
  intro a ha b hb
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  exact Sum.inl_ne_inr

theorem edges_nodup : B.edges.Nodup := by
  rw [B.edges_slots,List.nodup_append]
  refine ⟨nodup_map Sum.inl Sum.inl.inj (List.nodup_finRange _),
    nodup_map Sum.inr Sum.inr.inj (slots_nodup _),?_⟩
  intro a ha b hb
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hb
  exact Sum.inl_ne_inr

theorem faces_nodup : B.faces.Nodup := slots_nodup _

theorem inl_mem_vertices (x : Fin (n+1)) : Sum.inl x ∈ B.vertices := by
  simp [vertices]

@[simp] theorem inr_mem_vertices (j : J f) : Sum.inr j ∈ B.vertices ↔ hub (B.kind j) = true := by
  simp [vertices]

@[simp] theorem mem_edges (i : E e f) : i ∈ B.edges ↔ B.valid i := by
  rw [B.edges_slots]
  rcases i with i | ⟨j,i⟩
  · simp [valid]
  · simp [valid, mem_slots]

@[simp] theorem mem_faces (j : J f) (i : Nat) : (j,i) ∈ B.faces ↔ i < triangles (B.kind j) :=
  mem_slots _ j i

private theorem slot_counts (js : List (J f)) :
    (js.filter (fun j => hub (B.kind j))).length + (js.map (fun j => triangles (B.kind j))).sum =
      (js.map (fun j => added (B.kind j))).sum + js.length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have count := (counts (B.kind j)).2.2.2.2.2
    cases h : hub (B.kind j) <;> simp [h] at count ⊢ <;> omega

theorem euler (sphere : G.Spherical) : B.vertices.length+B.faces.length = B.edges.length+2 := by
  have parts := B.slot_counts (List.finRange (f+1))
  rw [List.length_finRange] at parts
  change n+1+(f+1) = e+2 at sphere
  simp only [vertices,faces,edges,List.length_append,List.length_map,List.length_finRange,
    List.length_flatMap,List.length_range]
  omega

end DFlat.Plane.Tile.Board
