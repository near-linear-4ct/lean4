import DFlat.Plane.CellGraph
import DFlat.Plane.OrderedRestriction

/-! A restricted face either takes the next original dart immediately
or turns along a ring past all darts on its removed side. -/
namespace DFlat.Plane.Rotation.Laminar
open Outside Recurrence.Tree Structure Restrict Classical
variable {n e f m k l : Nat} {G : Rotation n e f} {H : Rotation m k l}
  {L : List (List (Dart e))} {root : Fin (n+1)} {D : Domains n L} {cs : List (Part n L)}
  {c : Part n L} {i : Label L} {v : Fin (m+1) → Fin (n+1)}

def IncidentRing (c : Part n L) (i : Label L) : Prop := c.key = some i ∨ i ∈ c.kids

/-- A cell keeps the inside of its parent ring and the outside of
each child ring. -/
noncomputable def pieceSide (c : Part n L) (a : Cut G root i.val) : Bool :=
  if c.key = some i then a.away else a.sides.side root

theorem Decomposition.piece_region (d : Decomposition G L root D cs) (hc : c ∈ cs)
    (a : Cut G root i.val) (incident : IncidentRing c i) {x : Fin (n+1)} (hx : x ∈ piece D c) :
    a.sides.region (pieceSide c a) x := by
  have loc := (d.piece_location hc).mp hx
  by_cases key : c.key = some i
  · rw [pieceSide,ite_eq_left key]
    have h := List.mem_append.mp (loc.1 i key)
    rcases h with hb|hb
    · exact .inl (by rwa [d.boundary] at hb)
    · exact .inr ((d.core_iff_cut_open a x).mp hb).2
  · rw [pieceSide,ite_eq_right key,← a.outer_iff]
    exact fun h => loc.2 i (incident.resolve_left key) ((d.core_iff_cut_open a x).mpr h)

/-- An edge is induced exactly when both of its original endpoints
are in the represented piece. -/
theorem induced_piece_iff (image : ∀ x, x ∈ piece D c ↔ ∃ j, v j = x) (a : Dart e) :
    G.inducedEdges v a.1 ↔ Covers G D c a := by
  constructor
  · intro h
    exact ⟨(image _).mpr (h a.2),(image _).mpr (h (!a.2))⟩
  · rintro ⟨tail,head⟩ b
    have h : b = a.2 ∨ b = !a.2 := by cases b <;> cases a.2 <;> simp
    rcases h with rfl|rfl
    · exact (image _).mp tail
    · exact (image _).mp head

private theorem no_ring_edge_color {s : G.Sides i.val} (cy : G.Cycle i.val) (ex : s.Exact)
    {a : Dart e} (off : G.off i.val (G.head a)) :
    s.faceColor (G.face a) = s.faceColor (G.face (rev a)) := by
  apply Classical.byContradiction
  intro h
  rcases (ex a).mp h with ha|ha
  · exact off (cy.head_on ha)
  · exact off (List.mem_map_of_mem ha)

private theorem seek_boundary {s : G.Sides i.val} {q : Bool} (cy : G.Cycle i.val)
    (free : G.Chordless i.val) (ex : s.Exact) (rim : Rim G i.val q)
    (image : ∀ x, x ∈ piece D c ↔ ∃ j, v j = x)
    (region : ∀ x ∈ piece D c, s.region q x)
    (ring : ∀ x ∈ i.val.map G.tail, x ∈ piece D c)
    {x : Fin (n+1)} (hx : x ∈ i.val.map G.tail) {a b : Dart e}
    (seek : Seek G.around (fun a => G.inducedEdges v a.1) a b) :
    G.tail a = x → ¬s.on q a → b = rim.out x := by
  induction seek with
  | @found a good =>
    intro tail out
    have endRing : G.head a ∈ i.val.map G.tail := by
      apply Classical.byContradiction
      intro off
      have side := (region _ ((induced_piece_iff image a).mp good).2).resolve_left off
      exact out ((no_ring_edge_color cy ex off).trans ((s.at_tail (rev a) off).symm.trans side))
    have startRing : G.tail a ∈ i.val.map G.tail := tail.symm ▸ hx
    have retained := (s.edge_iff (q:=q) free).mpr ⟨⟨a,rfl,rfl⟩,.inl startRing,.inl endRing⟩
    have outerD := (s.outer_iff ex).mpr ⟨retained,out⟩
    exact (rim.first a outerD).symm.trans (congrArg rim.out tail)
  | @pass a b skip _ ih =>
    intro tail out
    have off : G.off i.val (G.head a) := fun h =>
      skip ((induced_piece_iff image _).mpr ⟨ring _ (tail.symm ▸ hx),ring _ h⟩)
    apply ih
    · simpa only [around,G.follows,rev_rev] using tail
    · unfold Sides.on around
      rw [G.stays,← no_ring_edge_color cy ex off]
      exact out

namespace Decomposition
variable (d : Decomposition G L root D cs)
include d

theorem cell_step_exposed (cuts : ∀ i : Label L, Cut G root i.val) (apart : Apart G L)
    (hc : c ∈ cs) (incident : IncidentRing c i)
    (image : ∀ x, x ∈ piece D c ↔ ∃ j, v j = x) (r : G.Restriction H v (G.inducedEdges v))
    (rim : Rim G i.val (pieceSide c (cuts i))) {a : Dart k}
    (out : outer i.val (pieceSide c (cuts i)) (r.lift a)) :
    r.lift (H.step a) = rim.out (G.head (r.lift a)) := by
  let s := (cuts i).sides
  have ring (x) (h : x ∈ i.val.map G.tail) : x ∈ piece D c :=
    (d.ring_mem_piece cuts apart hc (by rwa [d.boundary])).mpr incident
  apply seek_boundary (s:=s) (cuts i).cycle (cuts i).chordless (cuts i).exactCut rim image
    (fun x hx => d.piece_region hc (cuts i) incident hx) ring (out.nodes (cuts i).cycle).2 (r.step a)
    (G.follows _)
  unfold Sides.on
  rw [G.stays]
  exact ((s.outer_iff (cuts i).exactCut).mp out).2

/-- A vertex off all rings has all its neighbors in its own piece. -/
theorem piece_neighbor (t : G.Triangulated) (cuts : ∀ i : Label L, Cut G root i.val) (apart : Apart G L)
    (hc : c ∈ cs) {x y : Fin (n+1)} (hx : x ∈ piece D c) (off : offRings G L x) (edge : G.H x y) :
    y ∈ piece D c := by
  obtain ⟨a,tail,head⟩ := edge
  change G.head a = y at head
  have nonring : ¬∃ i : Label L, a ∈ i.val ∨ rev a ∈ i.val := by
    rintro ⟨i,h|h⟩
    · exact off _ i.property (tail ▸ List.mem_map_of_mem h)
    · have mem : G.tail a ∈ i.val.map G.tail := by
        simpa only [Rotation.head,rev_rev] using (cuts i).cycle.head_on h
      exact off _ i.property (tail ▸ mem)
  obtain ⟨b,hb,⟨mx,my⟩,_⟩ := d.edge_piece_unique t cuts apart nonring
  rw [tail] at mx
  change G.head a ∈ piece D b at my
  rw [head] at my
  have same := d.unique_own hc hb ((d.own_iff_piece_off off).mpr hx) ((d.own_iff_piece_off off).mpr mx)
  exact same.symm ▸ my

theorem near_piece (cuts : ∀ i : Label L, Cut G root i.val) (apart : Apart G L)
    (hc : c ∈ cs) (incident : IncidentRing c i) {x : Fin (n+1)}
    (near : (cuts i).sides.near (pieceSide c (cuts i)) x) : x ∈ piece D c := by
  let cut := cuts i
  obtain ⟨a,ha⟩ := cut.cycle.nonempty
  obtain ⟨r⟩ := d.ring_incidence cuts apart i ha
  by_cases key : c.key = some i
  · rw [pieceSide,ite_eq_left key] at near
    have conn := cut.near_component apart (cut.flank_near ha cut.away) near
    exact own_subset_piece (r.unique_child c hc key |>.symm ▸ ((r.child_component _).mpr conn).1)
  · rw [pieceSide,ite_eq_right key] at near
    have kid := incident.resolve_left key
    have conn := cut.near_component apart (cut.flank_near ha (cut.sides.side root)) near
    exact own_subset_piece (r.unique_parent c hc kid |>.symm ▸ ((r.parent_component _).mpr conn).1)

/-- The third vertex of a retained edge's original triangle is either
in the piece, or the dart points at the exposed face of an incident ring. -/
theorem face_regime (t : G.Triangulated) (cuts : ∀ i : Label L, Cut G root i.val) (apart : Apart G L)
    (hc : c ∈ cs) {a : Dart e} (keep : Covers G D c a) :
    G.opposite a ∈ piece D c ∨
      ∃ i, IncidentRing c i ∧ outer i.val (pieceSide c (cuts i)) a := by
  have edges := at_edge t true (d:=a) rfl rfl
  by_cases offT : offRings G L (G.tail a)
  · exact .inl (d.piece_neighbor t cuts apart hc keep.1 offT edges.2.2.1)
  by_cases offH : offRings G L (G.head a)
  · exact .inl (d.piece_neighbor t cuts apart hc keep.2 offH edges.2.2.2.1)
  obtain ⟨i,hi⟩ : ∃ i : Label L, G.tail a ∈ i.val.map G.tail := by
    apply Classical.byContradiction
    intro no
    exact offT (fun ds h m => no ⟨⟨ds,h⟩,m⟩)
  obtain ⟨j,hj⟩ : ∃ j : Label L, G.head a ∈ j.val.map G.tail := by
    apply Classical.byContradiction
    intro no
    exact offH (fun ds h m => no ⟨⟨ds,h⟩,m⟩)
  have same : i = j := Classical.byContradiction fun h => labels_no_edge apart h hi hj ⟨a,rfl,rfl⟩
  subst j
  let cut := cuts i
  let q := pieceSide c cut
  have incident := (d.ring_mem_piece cuts apart hc (by rwa [d.boundary])).mp keep.1
  by_cases on : cut.sides.on q a
  · have off := cut.sides.opposite_off t cut.cycle cut.chordless cut.exactCut (cut.occupied q) on hi hj
    have opp : G.tail (G.step (G.step a)) = G.opposite a := G.follows _
    have side := cut.sides.at_tail (G.step (G.step a)) (opp.symm ▸ off)
    rw [opp,G.stays,G.stays] at side
    have near : cut.sides.near q (G.opposite a) :=
      ⟨cut.sides.mem_inside.mpr ⟨off,side.trans on⟩,_,hi,edges.2.2.1⟩
    exact .inl (d.near_piece cuts apart hc incident near)
  · exact .inr ⟨i,incident,(cut.sides.outer_iff cut.exactCut).mpr
      ⟨(cut.sides.edge_iff cut.chordless).mpr ⟨⟨a,rfl,rfl⟩,.inl hi,.inl hj⟩,on⟩⟩

end Decomposition

theorem cell_step_kept (r : G.Restriction H v (G.inducedEdges v))
    (image : ∀ x, x ∈ piece D c ↔ ∃ j, v j = x) {a : Dart k}
    (third : G.opposite (r.lift a) ∈ piece D c) :
    r.lift (H.step a) = G.step (r.lift a) := by
  have edge := (induced_piece_iff image _).mp (r.lift_mem a)
  have next : G.inducedEdges v (G.step (r.lift a)).1 :=
    (induced_piece_iff image _).mpr ⟨(G.follows _).symm ▸ edge.2,third⟩
  exact (r.step a).unique (.found next)

theorem cell_triangle_steps (t : G.Triangulated) (r : G.Restriction H v (G.inducedEdges v))
    (image : ∀ x, x ∈ piece D c ↔ ∃ j, v j = x) {a : Dart k}
    (third : G.opposite (r.lift a) ∈ piece D c) :
    r.lift (H.step a) = G.step (r.lift a) ∧
      r.lift (H.step (H.step a)) = G.step (G.step (r.lift a)) ∧ H.step (H.step (H.step a)) = a := by
  have at0 := (induced_piece_iff image _).mp (r.lift_mem a)
  have first := cell_step_kept r image third
  have endpoint : G.head (G.step (G.step (r.lift a))) = G.tail (r.lift a) :=
    (G.follows _).symm.trans (congrArg G.tail (t.tri _))
  have second := cell_step_kept r image (a:=H.step a) (by
    rw [first,opposite,endpoint]
    exact at0.1)
  rw [first] at second
  have thirdStep := cell_step_kept r image (a:=H.step (H.step a)) (by
    rw [second,opposite,t.tri]
    exact at0.2)
  rw [second,t.tri] at thirdStep
  exact ⟨first,second,r.lift_inj thirdStep⟩

end DFlat.Plane.Rotation.Laminar
