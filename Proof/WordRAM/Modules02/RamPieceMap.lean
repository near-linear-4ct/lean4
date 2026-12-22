import RamPieceEdges
import DFlat.Plane.CellMap
import DFlat.Plane.SkipCost

/-! Number an induced cell rotation by the packed vertex and edge lists,
and bound each first-return rotation search using the ambient vertex degree. -/

namespace DFlat.Ram.Peel
open Plane Plane.Rotation Plane.Rotation.Laminar Plane.Restrict

variable {n e f m k l : ℕ} {G : Rotation n e f} {H : Rotation m k l}
    {ds : List (List (Plane.Dart e))} {root : Fin (n+1)} {D : Domains n ds}
    {cs : List (Part n ds)} {c : Part n ds} {vertex : Fin (m+1) → Fin (n+1)}
    {s : GraphMinor.Compute.State}

private theorem list_numbering {α : Type} {old xs : List α}
    (perm : old.Perm xs) (ndOld : old.Nodup) (ndNew : xs.Nodup) :
    ∃ E : Fin xs.length ≃ Fin old.length, ∀ i, old.get (E i) = xs.get i := by
  classical
  have hit (i : Fin xs.length) : ∃ j : Fin old.length, old.get j = xs.get i := by
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp (perm.mem_iff.mpr (xs.get_mem i))
    exact ⟨⟨j,hj⟩,eq⟩
  let f := fun i => (hit i).choose
  have get (i : Fin xs.length) : old.get (f i) = xs.get i := (hit i).choose_spec
  have inj : Function.Injective f := fun a b eq =>
    ndNew.get_inj_iff.mp ((get a).symm.trans ((congrArg old.get eq).trans (get b)))
  have onto (j : Fin old.length) : ∃ i, f i = j := by
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp (perm.mem_iff.mp (old.get_mem j))
    exact ⟨⟨i,hi⟩,ndOld.get_inj_iff.mp ((get ⟨i,hi⟩).trans eq)⟩
  exact ⟨Equiv.ofBijective f ⟨inj,onto⟩,get⟩

/-- Any duplicate-free enumeration of the induced edge set gives the
same cell-face specification in that numbering. -/
theorem cell_map_in_order (d : Decomposition G ds root D cs) (tri : G.Triangulated)
    (cuts : ∀ i : Label ds, Cut G root i.val) (apart : Apart G ds) (hc : c ∈ cs)
    (vertex : Fin (m+1) → Fin (n+1)) (inj : ∀ i j, vertex i = vertex j → i = j)
    (image : ∀ x, x ∈ piece D c ↔ ∃ i, vertex i = x) (es : List (Fin e))
    (nd : es.Nodup) (covers : ∀ i, i ∈ es ↔ G.inducedEdges vertex i) :
    ∃ l, ∃ H : Rotation m es.length l, H.Simple ∧ H.Spherical ∧
      (∀ a b, H.H a b ↔ G.H (vertex a) (vertex b)) ∧
      ∃ r : G.Restriction H vertex (G.inducedEdges vertex),
        (∀ j, r.edge j = es.get j) ∧ CellFaces D c cuts r := by
  classical
  let old := (List.finRange e).filter (fun i => decide (G.inducedEdges vertex i))
  obtain ⟨l,H,_,_,adj,r,order,_⟩ := d.cell_map_exists tri cuts apart hc vertex inj image
  have ndOld : old.Nodup := (List.nodup_finRange _).filter _
  have perm : old.Perm es :=
    (List.perm_ext_iff_of_nodup ndOld nd).mpr (fun i => by simp [old,covers])
  obtain ⟨E,get⟩ := list_numbering perm ndOld nd
  let R : Plane.Dart old.length ≃ Plane.Dart es.length := Equiv.prodCongr E.symm (Equiv.refl Bool)
  have revs (a : Plane.Dart old.length) : R (Plane.rev a) = Plane.rev (R a) := rfl
  let H' := Physical.relabel H R revs
  let r' : G.Restriction H' vertex (G.inducedEdges vertex) :=
    { edge := fun i => r.edge (E i)
      vertex_inj := r.vertex_inj
      edge_inj := fun _ _ eq => E.injective (r.edge_inj _ _ eq)
      image := fun i => (r.image i).trans
        ⟨fun ⟨j,h⟩ => ⟨E.symm j, by rw [E.apply_symm_apply]; exact h⟩,
          fun ⟨j,h⟩ => ⟨E j,h⟩⟩
      tail := fun a => r.tail (R.symm a)
      step := fun a => by
        change Seek G.around (fun b => G.inducedEdges vertex b.1)
          (G.step (r.lift (R.symm a))) (r.lift (R.symm (R (H.step (R.symm a)))))
        rw [R.symm_apply_apply]
        exact r.step (R.symm a) }
  refine ⟨l,H',r'.simple ⟨tri.noLoop,tri.unique⟩,r'.spherical tri.sphere,?_,r',?_,?_⟩
  · intro a b
    exact (Physical.tail_adj H R revs a b).trans (adj a b)
  · intro j
    exact (order (E j)).trans (get j)
  · exact ⟨d.cell_face_classify tri cuts apart hc image r',
      fun _ h => d.cell_boundary cuts apart hc h image r',
      fun _ _ ne _ _ => boundary_faces_distinct cuts apart r' ne,
      fun i _ => boundary_not_retained (cuts i) r',
      fun _ => cell_retains_original tri r' image⟩

private theorem seek_count_unique {α : Type} {next : α → α} {keep : α → Prop}
    {a b c : α} {k l : ℕ} (first : SeekCost next keep a b k) (second : SeekCost next keep a c l) :
    k = l := by
  induction first generalizing c l with
  | found yes =>
    cases second with
    | found => rfl
    | pass no _ => exact (no yes).elim
  | pass no _ ih =>
    cases second with
    | found yes => exact (no yes).elim
    | pass _ h => exact congrArg (fun i => i+1) (ih h)

private theorem seek_trace {α β : Type} {next : α → α} {keep : α → Prop}
    {a b : α} {n : ℕ} (cost : SeekCost next keep a b n)
    (label : α → β) (stay : ∀ x, label (next x) = label x) :
    ∃ xs : List α, xs.length = n ∧ xs.Nodup ∧
      (∀ x ∈ xs, label x = label a) ∧
      ∀ x ∈ xs, ∃ k ≤ n, SeekCost next keep x b k := by
  induction cost with
  | @found x yes =>
    refine ⟨[x],rfl,by simp,?_ ,?_⟩
    · intro y hy
      rw [List.mem_singleton.mp hy]
    · intro y hy
      simpa only [List.mem_singleton.mp hy] using
        (show ∃ k ≤ 1, SeekCost next keep x x k from ⟨1,le_rfl,.found yes⟩)
  | @pass x y n no cost ih =>
    obtain ⟨xs,len,nd,labels,suffix⟩ := ih
    have fresh : x ∉ xs := by
      intro hx
      obtain ⟨k,le,h⟩ := suffix x hx
      have bad := seek_count_unique (.pass no cost) h
      omega
    refine ⟨x::xs,by simp [len],List.nodup_cons.mpr ⟨fresh,nd⟩,?_ ,?_⟩
    · intro z h
      rcases List.mem_cons.mp h with rfl|hz
      · rfl
      · exact (labels z hz).trans (stay x)
    · intro z h
      rcases List.mem_cons.mp h with rfl|hz
      · exact ⟨n+1,le_rfl,.pass no cost⟩
      · obtain ⟨j,le,p⟩ := suffix z hz
        exact ⟨j,le.trans (Nat.le_succ _),p⟩

theorem seek_cost_degree (tri : G.Triangulated) {keep : Plane.Dart e → Prop}
    {a b : Plane.Dart e} {steps : ℕ} (cost : SeekCost G.around keep a b steps) :
    steps ≤ tri.graph.degree (G.tail a) := by
  have stay (x : Plane.Dart e) : G.tail (G.around x) = G.tail x :=
    (G.follows (Plane.rev x)).trans (congrArg G.tail (Plane.rev_rev x))
  obtain ⟨xs,len,nd,tails,_⟩ := seek_trace cost G.tail stay
  have heads : (xs.map G.head).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro x y hx hy ne eq
    exact ne (tri.unique x y ((tails x hx).trans (tails y hy).symm) eq)
  have sub : xs.map G.head ⊆ tri.graph.nb (G.tail a) := by
    intro y mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    exact (tri.adjacency _ _).mpr ⟨x,tails x hx,rfl⟩
  simpa only [List.length_map,len,DFlat.Charge.Graph.degree] using heads.length_le_of_subset sub

theorem cell_seek_retained (image : ∀ x, x ∈ piece D c ↔ ∃ j, vertex j = x)
    (r : G.Restriction H vertex (G.inducedEdges vertex)) (a : Plane.Dart k)
    (third : G.opposite (r.lift a) ∈ piece D c) :
    SeekCost G.around (fun b => G.inducedEdges vertex b.1)
      (G.step (r.lift a)) (r.lift (H.step a)) 1 := by
  have eq := cell_step_kept r image third
  have one : G.inducedEdges vertex (G.step (r.lift a)).1 := eq ▸ r.lift_mem (H.step a)
  rw [eq]
  exact .found one

theorem cell_seek_bound (d : Decomposition G ds root D cs) (tri : G.Triangulated)
    (cuts : ∀ i : Label ds, Cut G root i.val) (apart : Apart G ds) (hc : c ∈ cs)
    (image : ∀ x, x ∈ piece D c ↔ ∃ j, vertex j = x)
    (r : G.Restriction H vertex (G.inducedEdges vertex))
    (low : ∀ l ∈ ds, ∀ x ∈ l.map G.tail, tri.graph.degree x ≤ 12) (a : Plane.Dart k) :
    ∃ steps, SeekCost G.around (fun b => G.inducedEdges vertex b.1)
      (G.step (r.lift a)) (r.lift (H.step a)) steps ∧
      steps ≤ 12 ∧ (offRings G ds (G.head (r.lift a)) → steps ≤ 1) := by
  have cover := (induced_piece_iff image _).mp (r.lift_mem a)
  rcases d.face_regime tri cuts apart hc cover with third|⟨i,_,boundary⟩
  · exact ⟨1,cell_seek_retained image r a third,by decide,fun _ => le_rfl⟩
  · obtain ⟨steps,reads⟩ := (r.step a).exists_cost
    have ring := (boundary.nodes (cuts i).cycle).2
    have deg := seek_cost_degree tri reads
    rw [show G.tail (G.step (r.lift a)) = G.head (r.lift a) from G.follows _] at deg
    exact ⟨steps,reads,deg.trans (low _ i.property _ ring),fun off => (off _ i.property ring).elim⟩

theorem piece_map_exists (o : Ordered G ds s) (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (c : Part n ds) (hc : c ∈ o.cells) (z : Fin (n+1)) (hz : z ∈ c.own)
    (offZ : offRings G ds z) :
    let vs := pieceVertices o c z
    let es := pieceEdges o c z
    let cuts (i : Label ds) := make tri (obs _ i.property) (free _ i.property) (o.decomposition.off _ i.property)
    ∃ (vertex : Fin (vs.length-1+1) → Fin (n+1)) (l : ℕ)
      (H : Rotation (vs.length-1) es.length l), (∀ i, vs[i.val]? = some (vertex i)) ∧
      (∀ x, x ∈ piece o.domains c ↔ ∃ j, vertex j = x) ∧
      H.Simple ∧ H.Spherical ∧ (∀ a b, H.H a b ↔ G.H (vertex a) (vertex b)) ∧
      ∃ r : G.Restriction H vertex (G.inducedEdges vertex),
        (∀ i, r.edge i = es.get i) ∧ CellFaces o.domains c cuts r := by
  dsimp only
  let vs := pieceVertices o c z
  have zmem : z ∈ vs :=
    (piece_vertices_perm o tri obs free apart c hc z hz offZ).mem_iff.mpr (own_subset_piece hz)
  have pos := List.length_pos_of_mem zmem
  have length : vs.length-1+1 = vs.length := by omega
  let vertex (i : Fin (vs.length-1+1)) := vs.get (Fin.cast length i)
  have nodup := piece_vertices_nodup o tri obs free apart c hc z hz offZ
  have injective (i j) (eq : vertex i = vertex j) : i = j := by
    have same : Fin.cast length i = Fin.cast length j := nodup.get_inj_iff.mp eq
    exact Fin.ext (congrArg (fun k : Fin vs.length => k.val) same)
  have image (x) : x ∈ piece o.domains c ↔ ∃ j, vertex j = x := by
    rw [piece_vertices_image o tri obs free apart c hc z hz offZ]
    exact ⟨fun ⟨j,eq⟩ => ⟨Fin.cast length.symm j,by simpa [vertex] using eq⟩,
      fun ⟨j,eq⟩ => ⟨Fin.cast length j,eq⟩⟩
  let cuts (i : Label ds) := make tri (obs _ i.property) (free _ i.property) (o.decomposition.off _ i.property)
  obtain ⟨l,H,simple,sphere,adj,r,number,faces⟩ :=
    cell_map_in_order o.decomposition tri cuts apart hc vertex injective image (pieceEdges o c z)
      (piece_edges_nodup o tri obs free apart c hc z hz offZ)
      (piece_edges_induced o tri obs free apart c hc z hz offZ image)
  exact ⟨vertex,l,H,fun i => List.getElem?_eq_getElem (i.isLt.trans_le length.le),
    image,simple,sphere,adj,r,number,faces⟩

end DFlat.Ram.Peel
