import DFlat.Plane.CellPolygon
import DFlat.Plane.CellModes

/-! Read the ambient ring in the exact order chosen by the cell polygon.
The starting position and orientation may change, while the vertices
and the undirected ring edges agree. -/
namespace DFlat.Plane.Rotation.Laminar
open Tile
variable {n e f m k l : Nat} {G : Rotation n e f} {H : Rotation m k l}
  {v : Fin (m+1) → Fin (n+1)} {keep : Fin e → Prop} {j : Fin (l+1)}
  {ds : List (Dart e)} {side : Bool} {kind : Kind}

def polygonDarts (r : G.Restriction H v keep) (b : Polygon H j kind) : List (Dart e) :=
  (List.range (rim kind)).map fun i => r.lift (b.dart i)

@[simp] theorem polygonDarts_length (r : G.Restriction H v keep) (b : Polygon H j kind) :
    (polygonDarts r b).length = rim kind := by simp [polygonDarts]

theorem polygonDarts_tails (r : G.Restriction H v keep) (b : Polygon H j kind) :
    (polygonDarts r b).map G.tail = (List.range (rim kind)).map (fun i => v (H.tail (b.dart i))) := by
  simp [polygonDarts,List.map_map,Function.comp_def,r.tail]

theorem BoundaryFace.mem_polygonDarts {r : G.Restriction H v keep}
    (on : BoundaryFace r ds side j) (b : Polygon H j kind) (d : Dart e) :
    d ∈ polygonDarts r b ↔ outer ds side d := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact (on.dart_iff _).mp (b.onFace i (List.mem_range.mp hi))
  · intro h
    obtain ⟨xs,_,lift,faces⟩ := on
    have mem : d ∈ xs.map r.lift := lift.symm ▸ mem_orientedRing.mpr h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,hi,eq⟩ := b.onto a ((faces a).mpr ha)
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,congrArg r.lift eq⟩

theorem BoundaryFace.polygon_vertices_iff {r : G.Restriction H v keep}
    (on : BoundaryFace r ds side j) (cy : G.Cycle ds) (b : Polygon H j kind) (x : Fin (n+1)) :
    x ∈ (polygonDarts r b).map G.tail ↔ x ∈ ds.map G.tail := by
  constructor
  · intro h
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
    exact ((on.mem_polygonDarts b d).mp hd).nodes cy |>.1
  · intro h
    obtain ⟨a,ha,ea⟩ := (on.vertex_iff cy x).mpr h
    obtain ⟨i,hi,eq⟩ := b.onto a ha
    refine List.mem_map.mpr ⟨r.lift (b.dart i),List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,?_⟩
    rw [eq,r.tail,ea]

theorem BoundaryFace.polygon_edges_iff {r : G.Restriction H v keep}
    (on : BoundaryFace r ds side j) (b : Polygon H j kind) (d : Dart e) :
    (d ∈ polygonDarts r b ∨ rev d ∈ polygonDarts r b) ↔ (d ∈ ds ∨ rev d ∈ ds) := by
  rw [on.mem_polygonDarts b d,on.mem_polygonDarts b (rev d)]
  cases side
  · rfl
  · simp [outer,or_comm]

private theorem indexed_walk (dart : Nat → Dart e) (m : Nat)
    (next : ∀ i < m, G.head (dart i) = G.tail (dart ((i+1)%m))) :
    G.Walk (G.tail (dart 0)) ((List.range m).map dart) (G.tail (dart 0)) := by
  have go (k : Nat) (hk : k ≤ m) :
      G.Walk (G.tail (dart 0)) ((List.range k).map dart) (G.tail (dart (k%m))) := by
    induction k with
    | zero => simp [Walk]
    | succ i ih =>
      have hi : i < m := by omega
      have before := ih (Nat.le_of_lt hi)
      rw [Nat.mod_eq_of_lt hi] at before
      rw [List.range_succ,List.map_append,List.map_cons,List.map_nil]
      exact walk_concat.mpr ⟨_,before,rfl,next i hi⟩
  simpa only [Nat.mod_self] using go m (Nat.le_refl m)

/-- The lifted polygon darts are a closed chordless cycle in polygon
order, with the same vertex set and undirected edge set as the input. -/
theorem BoundaryFace.polygon_cycle {r : G.Restriction H v keep}
    (on : BoundaryFace r ds side j) (cy : G.Cycle ds) (free : G.Chordless ds)
    (b : Polygon H j kind) (size : rim kind = ds.length) :
    G.Cycle (polygonDarts r b) ∧ G.Chordless (polygonDarts r b) ∧
      (polygonDarts r b).map G.tail =
        (List.range (rim kind)).map (fun i => v (H.tail (b.dart i))) ∧
      (polygonDarts r b).length = ds.length ∧
      (∀ x, x ∈ (polygonDarts r b).map G.tail ↔ x ∈ ds.map G.tail) ∧
      ∀ d, (d ∈ polygonDarts r b ∨ rev d ∈ polygonDarts r b) ↔ (d ∈ ds ∨ rev d ∈ ds) := by
  have walk : G.Walk (G.tail (r.lift (b.dart 0))) (polygonDarts r b) (G.tail (r.lift (b.dart 0))) := by
    apply indexed_walk (G:=G) (fun i => r.lift (b.dart i)) (rim kind)
    intro i hi
    change G.head (r.lift (b.dart i)) = G.tail (r.lift (b.dart (successor kind i)))
    rw [r.head,r.tail,← b.next i hi,H.follows]
  have nd : ((polygonDarts r b).map G.tail).Nodup := by
    rw [polygonDarts_tails]
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i l hi hl ne eq
    exact ne (b.simple i l (List.mem_range.mp hi) (List.mem_range.mp hl) (r.vertex_inj _ _ eq))
  refine ⟨⟨by rw [polygonDarts_length,size]; exact cy.length,⟨_,walk⟩,nd⟩,?_,
    polygonDarts_tails r b,(polygonDarts_length r b).trans size,on.polygon_vertices_iff cy b,
    on.polygon_edges_iff b⟩
  intro d tail head
  exact (on.polygon_edges_iff b d).mpr (free d ((on.polygon_vertices_iff cy b _).mp tail)
    ((on.polygon_vertices_iff cy b _).mp head))

theorem BoundaryFace.exists_polygon_cycle {r : G.Restriction H v keep}
    (on : BoundaryFace r ds side j) (cy : G.Cycle ds) (free : G.Chordless ds)
    (b : Polygon H j kind) (size : rim kind = ds.length) :
    ∃ ds' : List (Dart e), G.Cycle ds' ∧ G.Chordless ds' ∧
      ds'.map G.tail = (List.range (rim kind)).map (fun i => v (H.tail (b.dart i))) ∧
      ds'.length = ds.length ∧ (∀ x, x ∈ ds'.map G.tail ↔ x ∈ ds.map G.tail) ∧
      ∀ d, (d ∈ ds' ∨ rev d ∈ ds') ↔ (d ∈ ds ∨ rev d ∈ ds) :=
  ⟨polygonDarts r b,on.polygon_cycle cy free b size⟩

theorem CellModes.RingRequest.valid_congr {r : CellModes.RingRequest (Fin (n+1))}
    {ds' : List (Dart e)} (size : ds'.length = ds.length)
    (mem : ∀ x, x ∈ ds'.map G.tail ↔ x ∈ ds.map G.tail) :
    r.Valid G ds' ↔ r.Valid G ds := by
  constructor
  · rintro ⟨len,start,drop⟩
    refine ⟨len.trans size,(mem _).mp start,?_⟩
    intro y h
    obtain ⟨fan,on,ne,no⟩ := drop y h
    exact ⟨fan,(mem _).mp on,ne,no⟩
  · rintro ⟨len,start,drop⟩
    refine ⟨len.trans size.symm,(mem _).mpr start,?_⟩
    intro y h
    obtain ⟨fan,on,ne,no⟩ := drop y h
    exact ⟨fan,(mem _).mpr on,ne,no⟩

theorem BoundaryFace.polygon_valid_iff {r : G.Restriction H v keep}
    (on : BoundaryFace r ds side j) (cy : G.Cycle ds) (b : Polygon H j kind) (size : rim kind = ds.length)
    (q : CellModes.RingRequest (Fin (n+1))) : q.Valid G (polygonDarts r b) ↔ q.Valid G ds :=
  CellModes.RingRequest.valid_congr ((polygonDarts_length r b).trans size) (on.polygon_vertices_iff cy b)

theorem CellModes.RingRequest.allows_congr {V : Type} [DecidableEq V] (q : CellModes.RingRequest V)
    {xs ys : List V} (mem : ∀ x, x ∈ xs ↔ x ∈ ys) (c : V → Outside.Color) :
    (q.rule xs).allows c ↔ (q.rule ys).allows c := by
  cases drop : q.drop with
  | some y => simp [CellModes.RingRequest.rule,drop]
  | none =>
    by_cases h : hub q.kind = true <;>
      simp [CellModes.RingRequest.rule,drop,h,Cycles.Replacement.allows,mem]

end DFlat.Plane.Rotation.Laminar
