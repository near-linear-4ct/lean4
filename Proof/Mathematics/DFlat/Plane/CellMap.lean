import DFlat.Plane.CellMapSeek

/-! The induced rotation of a cell retains the original triangular
faces and has one exposed face for each incident ring. -/
namespace DFlat.Plane.Rotation.Laminar
open Outside Recurrence.Tree Classical
variable {n e f m k l : Nat} {G : Rotation n e f} {H : Rotation m k l}
  {L : List (List (Dart e))} {root : Fin (n+1)} {D : Domains n L} {cs : List (Part n L)}
  {c : Part n L} {i : Label L} {v : Fin (m+1) → Fin (n+1)} {keep : Fin e → Prop}

def orientedRing (ds : List (Dart e)) (q : Bool) : List (Dart e) :=
  if q then ds.reverse.map rev else ds

@[simp] theorem mem_orientedRing {ds : List (Dart e)} {q : Bool} {a : Dart e} :
    a ∈ orientedRing ds q ↔ outer ds q a := by
  cases q
  · rfl
  · simp only [orientedRing,outer,↓reduceIte,List.mem_map,List.mem_reverse]
    constructor
    · rintro ⟨b,h,rfl⟩
      simpa only [rev_rev] using h
    · exact fun h => ⟨rev a,h,rev_rev a⟩

@[simp] theorem orientedRing_length (ds : List (Dart e)) (q : Bool) :
    (orientedRing ds q).length = ds.length := by cases q <;> simp [orientedRing]

private theorem walk_reverse {ds : List (Dart e)} {x y : Fin (n+1)} (w : G.Walk x ds y) :
    G.Walk y (ds.reverse.map rev) x := by
  induction ds generalizing x with
  | nil => exact w.symm
  | cons a ds ih =>
    change G.tail a = x ∧ G.Walk (G.head a) ds y at w
    rw [List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
    exact walk_concat.mpr ⟨_,ih w.2,rfl,by simpa only [Walk,head,rev_rev] using w.1⟩

private theorem oriented_nodup {ds : List (Dart e)} (cy : G.Cycle ds) (q : Bool) :
    (orientedRing ds q).Nodup := by
  have nd : ds.Nodup := (List.pairwise_map.mp cy.simple).imp
    (fun ne eq => ne (congrArg G.tail eq))
  cases q
  · exact nd
  · exact mapped rev (fun _ _ eq => by simpa only [rev_rev] using congrArg rev eq)
      ((List.reverse_perm _).nodup_iff.mpr nd)

private theorem face_iff_mem {m k l : Nat} {H : Rotation m k l} {ds : List (Dart k)}
    (p : H.Face ds) {a : Dart k} (mem : a ∈ ds) (b : Dart k) :
    H.face b = H.face a ↔ b ∈ ds := by
  obtain ⟨_,x,l,rfl,walk⟩ := p
  have color {d : Dart k} (h : d ∈ x::l) : H.face d = H.face x := by
    rcases List.mem_cons.mp h with rfl|m
    · rfl
    · exact walk.same _ (List.mem_append_left _ m)
  have next {d : Dart k} (h : d ∈ x::l) : H.step d ∈ x::l := by
    by_cases same : d = x
    · subst d
      cases l with
      | nil =>
        have eq := walk.1
        exact eq.symm ▸ List.mem_cons_self
      | cons y l =>
        have eq := walk.1
        exact eq.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self
    · have hn := walk.after d (List.mem_append_left _ ((List.mem_cons.mp h).resolve_left same)) same
      rcases List.mem_append.mp hn with m|m
      · exact List.mem_cons_of_mem _ m
      · exact List.mem_cons.mpr (.inl (List.mem_singleton.mp m))
  have stays {d : Dart k} (h : Orbit H.step x d) : d ∈ x::l := by
    induction h with
    | refl => exact List.mem_cons_self
    | next _ ih => exact next ih
  exact ⟨fun h => stays (H.faceCycle x b ((h.trans (color mem)).symm)),
    fun h => (color h).trans (color mem).symm⟩

private theorem face_of_lift_walk (lift : Dart k → Dart e) {xs : List (Dart k)}
    (simple : xs.Nodup) (nonempty : xs ≠ []) (walk : ∃ x, G.Walk x (xs.map lift) x)
    (next : ∀ a ∈ xs, ∀ b ∈ xs, G.head (lift a) = G.tail (lift b) → H.step a = b) : H.Face xs := by
  cases xs with
  | nil => contradiction
  | cons a rest =>
    obtain ⟨x,wx⟩ := walk
    change G.tail (lift a) = x ∧ G.Walk (G.head (lift a)) (rest.map lift) x at wx
    have closed : G.Walk (G.head (lift a)) (rest.map lift ++ [lift a]) (G.head (lift a)) :=
      walk_concat.mpr ⟨x,wx.2,wx.1,rfl⟩
    have build (ds : List (Dart k)) {b : Dart k} (bm : b ∈ a::rest) (sub : ds ⊆ a::rest)
        (w : G.Walk (G.head (lift b)) (ds.map lift ++ [lift a]) (G.head (lift a))) :
        H.Along b (ds ++ [a]) a := by
      induction ds generalizing b with
      | nil => exact ⟨next b bm a List.mem_cons_self w.1.symm,rfl⟩
      | cons z ds ih =>
        have zm := sub List.mem_cons_self
        exact ⟨next b bm z zm w.1.symm,ih zm (fun _ h => sub (List.mem_cons_of_mem _ h)) w.2⟩
    exact ⟨simple,a,rest,rfl,build rest List.mem_cons_self (fun _ h => List.mem_cons_of_mem _ h) closed⟩

private theorem lifted_list (r : G.Restriction H v keep) (ds : List (Dart e))
    (valid : ∀ a ∈ ds, keep a.1) : ∃ xs : List (Dart k), xs.map r.lift = ds := by
  induction ds with
  | nil => exact ⟨[],rfl⟩
  | cons d ds ih =>
    obtain ⟨a,ha⟩ := r.lift_onto d (valid d List.mem_cons_self)
    obtain ⟨xs,m⟩ := ih (fun a h => valid a (List.mem_cons_of_mem _ h))
    exact ⟨a::xs,by simp only [List.map_cons,ha,m]⟩

/-- The entire exposed face has the given ring's cyclic order and
orientation, with no additional darts. -/
def BoundaryFace (r : G.Restriction H v keep) (ds : List (Dart e)) (q : Bool) (face : Fin (l+1)) :
    Prop :=
  ∃ xs : List (Dart k), H.Face xs ∧ xs.map r.lift = orientedRing ds q ∧
    ∀ a, H.face a = face ↔ a ∈ xs

theorem BoundaryFace.dart_iff {r : G.Restriction H v keep} {ds : List (Dart e)}
    {q : Bool} {face : Fin (l+1)} (b : BoundaryFace r ds q face) (a : Dart k) :
    H.face a = face ↔ outer ds q (r.lift a) := by
  obtain ⟨xs,_,lift,faces⟩ := b
  rw [faces,← mem_orientedRing,← lift]
  constructor
  · exact List.mem_map_of_mem
  · intro h
    obtain ⟨a',ha',eq⟩ := List.mem_map.mp h
    exact r.lift_inj eq ▸ ha'

/-- The only vertices on this face are the original ring vertices. -/
theorem BoundaryFace.vertex_iff {r : G.Restriction H v keep} {ds : List (Dart e)}
    {q : Bool} {face : Fin (l+1)} (b : BoundaryFace r ds q face) (cy : G.Cycle ds) (x : Fin (n+1)) :
    (∃ a, H.face a = face ∧ v (H.tail a) = x) ↔ x ∈ ds.map G.tail := by
  constructor
  · rintro ⟨a,atFace,tail⟩
    have ring := ((b.dart_iff a).mp atFace).nodes cy |>.1
    rwa [r.tail a,tail] at ring
  · intro hx
    obtain ⟨rim⟩ := cy.rim q
    obtain ⟨xs,_,lift,F⟩ := b
    have m : rim.out x ∈ xs.map r.lift := lift.symm ▸ mem_orientedRing.mpr (rim.outer _ hx)
    obtain ⟨a,ha,ea⟩ := List.mem_map.mp m
    exact ⟨a,(F a).mpr ha,(r.tail a).symm.trans ((congrArg G.tail ea).trans (rim.start _ hx))⟩

theorem BoundaryFace.unique {r : G.Restriction H v keep} {ds : List (Dart e)} {q : Bool}
    {f₁ f₂ : Fin (l+1)} (a : BoundaryFace r ds q f₁) (b : BoundaryFace r ds q f₂) : f₁ = f₂ := by
  obtain ⟨d,hd⟩ := H.hasFace f₁
  exact hd.symm.trans ((b.dart_iff d).mpr ((a.dart_iff d).mp hd))

theorem Decomposition.cell_boundary (d : Decomposition G L root D cs)
    (cuts : ∀ i : Label L, Cut G root i.val) (apart : Apart G L) (hc : c ∈ cs)
    (incident : IncidentRing c i) (image : ∀ x, x ∈ piece D c ↔ ∃ j, v j = x)
    (r : G.Restriction H v (G.inducedEdges v)) :
    ∃ face, BoundaryFace r i.val (pieceSide c (cuts i)) face := by
  let a := cuts i
  let q := pieceSide c a
  let ring := orientedRing i.val q
  obtain ⟨rim⟩ := a.cycle.rim q
  have valid : ∀ b ∈ ring, G.inducedEdges v b.1 := by
    intro b h
    obtain ⟨tail,head⟩ := (mem_orientedRing.mp h).nodes a.cycle
    exact (induced_piece_iff image b).mpr
      ⟨(d.ring_mem_piece cuts apart hc (by rwa [d.boundary])).mpr incident,
       (d.ring_mem_piece cuts apart hc (by rwa [d.boundary])).mpr incident⟩
  obtain ⟨xs,lift⟩ := lifted_list r ring valid
  have nodup : xs.Nodup := by
    have m : (xs.map r.lift).Nodup := by rw [lift]; exact oriented_nodup a.cycle q
    exact (List.pairwise_map.mp m).imp (fun ne eq => ne (congrArg r.lift eq))
  have nonempty : xs ≠ [] := by
    intro nil
    have len := congrArg List.length lift
    simp only [nil,List.map_nil,List.length_nil,ring,orientedRing_length] at len
    have := a.cycle.length
    omega
  have walk : ∃ x, G.Walk x (xs.map r.lift) x := by
    rw [lift]
    obtain ⟨x,w⟩ := a.cycle.closed
    refine ⟨x,?_⟩
    cases side : q
    · simpa [ring,side,orientedRing] using w
    · simpa [ring,side,orientedRing] using walk_reverse w
  have next (x) (hx : x ∈ xs) (y) (hy : y ∈ xs)
      (join : G.head (r.lift x) = G.tail (r.lift y)) : H.step x = y := by
    have mx : r.lift x ∈ ring := lift ▸ List.mem_map_of_mem hx
    have my : r.lift y ∈ ring := lift ▸ List.mem_map_of_mem hy
    apply r.lift_inj
    rw [d.cell_step_exposed cuts apart hc incident image r rim (mem_orientedRing.mp mx),
      join,rim.first _ (mem_orientedRing.mp my)]
  have face := face_of_lift_walk r.lift nodup nonempty walk next
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs nonempty
  exact ⟨H.face x,xs,face,lift,face_iff_mem face hx⟩

private theorem triangle_face {n e f : Nat} {R : Rotation n e f} (simple : R.Simple)
    {a : Dart e} (close : R.step (R.step (R.step a)) = a) :
    R.Face [a,R.step a,R.step (R.step a)] := by
  have ne (b : Dart e) : R.step b ≠ b := fun eq =>
    simple.noLoop b ((congrArg R.tail eq).symm.trans (R.follows b))
  have longer : a ≠ R.step (R.step a) := fun eq =>
    ne a ((congrArg R.step eq).trans close)
  refine ⟨by simp [Ne.symm (ne a),longer,Ne.symm (ne (R.step a))],a,
    [R.step a,R.step (R.step a)],rfl,rfl,rfl,close,rfl⟩

/-- Both face walks are the three darts of the same original triangle. -/
def RetainedTriangle (r : G.Restriction H v keep) (face : Fin (l+1)) : Prop :=
  ∃ a : Dart k, H.face a = face ∧
    let xs := [a,H.step a,H.step (H.step a)]
    H.Face xs ∧ G.Face (xs.map r.lift) ∧
      xs.map r.lift = [r.lift a,G.step (r.lift a),G.step (G.step (r.lift a))] ∧
      ∀ b, H.face b = face ↔ b ∈ xs

theorem cell_retained_face (t : G.Triangulated) (r : G.Restriction H v (G.inducedEdges v))
    (image : ∀ x, x ∈ piece D c ↔ ∃ j, v j = x) {a : Dart k}
    (third : G.opposite (r.lift a) ∈ piece D c) : RetainedTriangle r (H.face a) := by
  obtain ⟨first,second,close⟩ := cell_triangle_steps t r image third
  have simple : G.Simple := ⟨t.noLoop,t.unique⟩
  have f := triangle_face (r.simple simple) close
  have eq : [a,H.step a,H.step (H.step a)].map r.lift =
      [r.lift a,G.step (r.lift a),G.step (G.step (r.lift a))] := by simp only [List.map_cons,List.map_nil,first,second]
  refine ⟨a,rfl,f,?_,eq,face_iff_mem f List.mem_cons_self⟩
  rw [eq]
  exact triangle_face simple (t.tri _)

/-- In particular, every original triangle with its three vertices in
the piece has a corresponding face in the restriction. -/
theorem cell_retains_original (t : G.Triangulated) (r : G.Restriction H v (G.inducedEdges v))
    (image : ∀ x, x ∈ piece D c ↔ ∃ j, v j = x) {a : Dart e}
    (edge : Covers G D c a) (third : G.opposite a ∈ piece D c) :
    ∃ b, r.lift b = a ∧ RetainedTriangle r (H.face b) := by
  obtain ⟨b,eq⟩ := r.lift_onto a ((induced_piece_iff image a).mpr edge)
  exact ⟨b,eq,cell_retained_face t r image (by rwa [eq])⟩

theorem Decomposition.cell_face_classify (d : Decomposition G L root D cs) (t : G.Triangulated)
    (cuts : ∀ i : Label L, Cut G root i.val) (apart : Apart G L) (hc : c ∈ cs)
    (image : ∀ x, x ∈ piece D c ↔ ∃ j, v j = x) (r : G.Restriction H v (G.inducedEdges v))
    (face : Fin (l+1)) :
    RetainedTriangle r face ∨ ∃ i, IncidentRing c i ∧ BoundaryFace r i.val (pieceSide c (cuts i)) face := by
  obtain ⟨a,rfl⟩ := H.hasFace face
  have cover := (induced_piece_iff image _).mp (r.lift_mem a)
  rcases d.face_regime t cuts apart hc cover with third|⟨i,incident,out⟩
  · exact .inl (cell_retained_face t r image third)
  · obtain ⟨f,boundary⟩ := d.cell_boundary cuts apart hc incident image r
    have eq := (boundary.dart_iff _).mpr out
    exact .inr ⟨i,incident,eq.symm ▸ boundary⟩

theorem pieceSide_key (a : Cut G root i.val) (key : c.key = some i) :
    pieceSide c a = a.away := ite_eq_left key

theorem Decomposition.pieceSide_kid (d : Decomposition G L root D cs)
    (hc : c ∈ cs) (a : Cut G root i.val) (kid : i ∈ c.kids) : pieceSide c a = a.sides.side root := by
  apply ite_eq_right
  intro key
  have below := ((d.direct c hc).1 i).mp kid |>.1
  rw [key] at below
  exact D.irrefl i below

theorem boundary_faces_distinct (cuts : ∀ i : Label L, Cut G root i.val) (apart : Apart G L)
    (r : G.Restriction H v keep) {j : Label L} (ne : i ≠ j) {f₁ f₂ : Fin (l+1)}
    (b₁ : BoundaryFace r i.val (pieceSide c (cuts i)) f₁)
    (b₂ : BoundaryFace r j.val (pieceSide c (cuts j)) f₂) : f₁ ≠ f₂ := by
  rintro rfl
  obtain ⟨a,ha⟩ := H.hasFace f₁
  have on₁ := ((b₁.dart_iff a).mp ha).nodes (cuts i).cycle |>.1
  have on₂ := ((b₂.dart_iff a).mp ha).nodes (cuts j).cycle |>.1
  exact labels_disjoint apart ne _ on₁ on₂

theorem boundary_not_retained (cut : Cut G root i.val)
    (r : G.Restriction H v keep) {face : Fin (l+1)}
    (boundary : BoundaryFace r i.val (pieceSide c cut) face) : ¬ RetainedTriangle r face := by
  rintro ⟨a,f₀,_,_,same,_⟩
  let q := pieceSide c cut
  have out : outer i.val q (r.lift a) := (boundary.dart_iff a).mp f₀
  have next := (boundary.dart_iff (H.step a)).mp ((H.stays a).trans f₀)
  have step : r.lift (H.step a) = G.step (r.lift a) := by
    have eq := congrArg (fun (xs : List (Dart e)) => xs[1]?) same
    simpa using eq
  have ring := next.nodes cut.cycle |>.2
  rw [step] at ring
  have on : cut.sides.on (!q) (r.lift a) :=
    (show ∀ b q : Bool, b ≠ q → b = !q by decide) _ _ ((cut.sides.outer_iff cut.exactCut).mp out).2
  obtain ⟨tail,head⟩ := out.nodes cut.cycle
  exact cut.sides.opposite_off cut.tri cut.cycle cut.chordless cut.exactCut (cut.occupied (!q))
    on tail head ring

/-- The complete face description of an induced cell rotation. -/
structure CellFaces (D : Domains n L) (c : Part n L) (cuts : ∀ i : Label L, Cut G root i.val)
    (r : G.Restriction H v keep) : Prop where
  classify : ∀ face, RetainedTriangle r face ∨
    ∃ i, IncidentRing c i ∧ BoundaryFace r i.val (pieceSide c (cuts i)) face
  exposed : ∀ i, IncidentRing c i → ∃ face, BoundaryFace r i.val (pieceSide c (cuts i)) face
  distinct : ∀ i j, i ≠ j → ∀ f₁ f₂,
    BoundaryFace r i.val (pieceSide c (cuts i)) f₁ →
    BoundaryFace r j.val (pieceSide c (cuts j)) f₂ → f₁ ≠ f₂
  disjoint : ∀ i face, BoundaryFace r i.val (pieceSide c (cuts i)) face → ¬ RetainedTriangle r face
  original : ∀ a, Covers G D c a → G.opposite a ∈ piece D c →
    ∃ b, r.lift b = a ∧ RetainedTriangle r (H.face b)

private theorem connected_preimage {A : Fin (n+1) → Prop}
    (inj : ∀ i j, v i = v j → i = j) (image : ∀ x, A x ↔ ∃ j, v j = x)
    (conn : Connected G.H A) : Connected (fun i j => G.H (v i) (v j)) (fun _ => True) := by
  have lift {x y : Fin (n+1)} (path : Inside G.H A x y) :
      A x ∧ A y ∧ ∀ a b, v a = x → v b = y →
        Inside (fun i j => G.H (v i) (v j)) (fun _ => True) a b := by
    induction path with
    | stay h =>
      refine ⟨h,h,?_⟩
      intro a b ha hb
      have eq := inj a b (ha.trans hb.symm)
      subst b
      exact .stay trivial
    | edge e l r => exact ⟨l,r,fun a b ha hb => .edge (by rwa [ha,hb]) trivial trivial⟩
    | rev _ ih =>
      exact ⟨ih.2.1,ih.1,fun a b ha hb => (ih.2.2 b a hb ha).rev⟩
    | @trans x y z _ _ first last =>
      obtain ⟨u,mid⟩ := (image y).mp first.2.1
      exact ⟨first.1,last.2.1,fun a b ha hb =>
        (first.2.2 a u ha mid).trans (last.2.2 u b mid hb)⟩
  intro a b _ _
  have p := conn _ _ ((image _).mpr ⟨a,rfl⟩) ((image _).mpr ⟨b,rfl⟩)
  exact (lift p).2.2 a b rfl rfl

theorem Decomposition.piece_enumeration (d : Decomposition G L root D cs) (t : G.Triangulated)
    (cuts : ∀ i : Label L, Cut G root i.val) (apart : Apart G L) (hc : c ∈ cs) :
    ∃ v : Fin ((piece D c).length-1+1) → Fin (n+1),
      (∀ i j, v i = v j → i = j) ∧ (∀ x, x ∈ piece D c ↔ ∃ i, v i = x) ∧
      ∀ i, (piece D c)[i.val]? = some (v i) := by
  let vs := piece D c
  obtain ⟨x,hx,_⟩ := d.piece_nonboundary t cuts apart hc
  have pos : 0 < vs.length := List.length_pos_of_mem hx
  have same : vs.length-1+1 = vs.length := by omega
  have bound (i : Fin (vs.length-1+1)) : i.val < vs.length :=
    Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq same)
  let v (i : Fin (vs.length-1+1)) := vs[i.val]'(bound i)
  refine ⟨v,?_,?_,?_⟩
  · intro i j eq
    exact Fin.ext ((d.piece_nodup hc).getElem_inj.mp eq)
  · intro x
    constructor
    · intro mem
      obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp mem
      exact ⟨⟨j,Nat.lt_of_lt_of_le hj (Nat.le_of_eq same.symm)⟩,e⟩
    · rintro ⟨i,rfl⟩
      exact List.getElem_mem (bound i)
  · intro i
    exact List.getElem?_eq_getElem (bound i)

/-- Restrict to the induced cell map and preserve the increasing order
of the original edge IDs. Any vertex numbering of the piece is allowed. -/
theorem Decomposition.cell_map_exists (d : Decomposition G L root D cs) (t : G.Triangulated)
    (cuts : ∀ i : Label L, Cut G root i.val) (apart : Apart G L) (hc : c ∈ cs)
    (v : Fin (m+1) → Fin (n+1)) (inj : ∀ i j, v i = v j → i = j)
    (image : ∀ x, x ∈ piece D c ↔ ∃ i, v i = x) :
    let es := (List.finRange e).filter fun i => decide (G.inducedEdges v i)
    ∃ l, ∃ H : Rotation m es.length l, H.Simple ∧ H.Spherical ∧
      (∀ a b, H.H a b ↔ G.H (v a) (v b)) ∧
      ∃ r : G.Restriction H v (G.inducedEdges v), (∀ j, r.edge j = es.get j) ∧ CellFaces D c cuts r := by
  have conn := connected_preimage (G:=G) inj image (d.piece_connected t cuts apart hc)
  obtain ⟨x,inPiece,off⟩ := d.piece_nonboundary t cuts apart hc
  have minDegree : 3 ≤ (t.graph.nb x).length := t.localTriangles.minDeg x
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil (t.graph.nb x) (by intro nil; simp [nil] at minDegree)
  have edge := (t.adjacency x y).mp hy
  have yIn := d.piece_neighbor t cuts apart hc inPiece off edge
  obtain ⟨a,ea⟩ := (image x).mp inPiece
  obtain ⟨b,eb⟩ := (image y).mp yIn
  have someEdge : ∃ a b, G.H (v a) (v b) := ⟨a,b,by rwa [ea,eb]⟩
  obtain ⟨l,H,simple,sphere,adj,r,order⟩ :=
    G.restrict_induced_ordered t.sphere ⟨t.noLoop,t.unique⟩ v inj someEdge conn
  exact ⟨l,H,simple,sphere,adj,r,order,
    ⟨d.cell_face_classify t cuts apart hc image r,fun _ h => d.cell_boundary cuts apart hc h image r,
      fun _ _ ne _ _ => boundary_faces_distinct cuts apart r ne,
      fun i _ => boundary_not_retained (cuts i) r,
      fun _ => cell_retains_original t r image⟩⟩

end DFlat.Plane.Rotation.Laminar
