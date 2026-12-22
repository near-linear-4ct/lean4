import DFlat.Plane.CutTree

/-! A piece retains its cell's own vertices and its parent ring. The
child rings already belong to the cell's own vertices. -/
namespace DFlat.Plane.Rotation.Laminar
open Outside Recurrence.Tree
variable {n e f : Nat} {G : Rotation n e f} {L : List (List (Dart e))}
  {root : Fin (n+1)} {D : Domains n L} {cs : List (Part n L)}
  {c p : Part n L} {x y : Fin (n+1)}

def parentRing (D : Domains n L) (c : Part n L) : List (Fin (n+1)) :=
  match c.key with
  | none => []
  | some i => D.border i

def piece (D : Domains n L) (c : Part n L) : List (Fin (n+1)) :=
  c.own ++ parentRing D c

def SharedRing (c p : Part n L) (i : Label L) : Prop :=
  (c.key = some i ∧ i ∈ p.kids) ∨ (p.key = some i ∧ i ∈ c.kids)

def Covers (G : Rotation n e f) (D : Domains n L) (c : Part n L) (a : Dart e) : Prop :=
  G.tail a ∈ piece D c ∧ G.head a ∈ piece D c

theorem own_subset_piece : c.own ⊆ piece D c := fun _ h => List.mem_append_left _ h

theorem mem_parentRing : x ∈ parentRing D c ↔ ∃ i, c.key = some i ∧ x ∈ D.border i := by
  cases h : c.key <;> simp [parentRing,h]

theorem piece_length : (piece D c).length = c.own.length + (parentRing D c).length := by simp [piece]

private theorem own_iff (desc : D.Describes (List.finRange (n+1)) c) :
    x ∈ c.own ↔ (∀ i, c.key = some i → x ∈ D.core i) ∧ ∀ i ∈ c.kids, x ∉ D.core i := by
  rw [desc.2,D.remainder_mem]
  have domain : x ∈ D.domain c.key (List.finRange (n+1)) ↔ ∀ i, c.key = some i → x ∈ D.core i := by
    cases c.key <;> simp [Regions.domain]
  rw [domain]

private theorem cuts_obstructing (cuts : ∀ i : Label L, Cut G root i.val) (ds : List (Dart e))
    (mem : ds ∈ L) : G.Obstructing ds :=
  let a := cuts ⟨ds,mem⟩
  ⟨a.cycle,a.size,a.sides,a.exactCut,a.occupied⟩

private theorem cuts_chordless (cuts : ∀ i : Label L, Cut G root i.val) (ds : List (Dart e))
    (mem : ds ∈ L) : G.Chordless ds :=
  (cuts ⟨ds,mem⟩).chordless

private theorem off_iff_no_ring :
    offRings G L x ↔ ¬ ∃ i : Label L, x ∈ i.val.map G.tail := by
  constructor
  · exact fun h ⟨i,r⟩ => h _ i.property r
  · exact fun h ds mem r => h ⟨⟨ds,mem⟩,r⟩

private theorem path_in_component {A B : Fin (n+1) → Prop} {a u v : Fin (n+1)}
    (path : Inside G.H A u v) (start : Inside G.H A a u)
    (keep : ∀ z, Inside G.H A a z → B z) : Inside G.H B u v := by
  induction path with
  | stay _ => exact .stay (keep _ start)
  | edge e l r => exact .edge e (keep _ start) (keep _ (start.trans (.edge e l r)))
  | rev p ih => exact (ih (start.trans p.rev)).rev
  | trans p _ ih jh => exact (ih start).trans (jh (start.trans p))

namespace Decomposition
variable (d : Decomposition G L root D cs)
include d

theorem own_nodup (hc : c ∈ cs) : c.own.Nodup := by
  have nd := d.vertices.nodup_iff.mpr (List.nodup_finRange _)
  exact (List.pairwise_flatMap.mp nd).1 c hc

theorem unique_own (hc : c ∈ cs) (hp : p ∈ cs) (hx : x ∈ c.own) (hy : x ∈ p.own) : c = p := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨a,ha,ea⟩ := List.mem_iff_getElem.mp hc
  obtain ⟨b,hb,eb⟩ := List.mem_iff_getElem.mp hp
  have diff : a ≠ b := fun h => ne (ea.symm.trans (h ▸ eb))
  have nd := d.vertices.nodup_iff.mpr (List.nodup_finRange _)
  have pair := (List.pairwise_flatMap.mp nd).2
  rw [← ea] at hx
  rw [← eb] at hy
  rcases Nat.lt_or_gt_of_ne diff with h|h
  · exact (List.pairwise_iff_getElem.mp pair a b ha hb h _ hx _ hy) rfl
  · exact (List.pairwise_iff_getElem.mp pair b a hb ha h _ hy _ hx) rfl

theorem piece_nodup (hc : c ∈ cs) : (piece D c).Nodup := by
  rw [piece,List.nodup_append]
  refine ⟨d.own_nodup hc,?_,?_⟩
  · cases key : c.key with
    | none => simp [parentRing,key]
    | some i => simpa [parentRing,key] using D.nd i
  · rintro z hz y hy rfl
    obtain ⟨i,key,ring⟩ := mem_parentRing.mp hy
    exact D.separate i z ring ((own_iff (d.direct c hc)).mp hz |>.1 i key)

theorem piece_location (hc : c ∈ cs) :
    x ∈ piece D c ↔ (∀ i, c.key = some i → x ∈ D.closed i) ∧ ∀ j ∈ c.kids, x ∉ D.core j := by
  have desc := d.direct c hc
  rw [piece,List.mem_append,mem_parentRing,own_iff desc]
  constructor
  · rintro (⟨core,out⟩|⟨i,key,ring⟩)
    · exact ⟨fun j h => D.core_sub _ (core j h),out⟩
    · refine ⟨?_,?_⟩
      · intro j h
        have eq : j = i := Option.some.inj (h.symm.trans key)
        subst j
        exact D.ring_sub _ ring
      · intro j hj h
        have below : D.below j i := by simpa [Regions.under,key] using ((desc.1 j).mp hj).1
        exact D.separate i x ring (below (D.core_sub _ h))
  · rintro ⟨h,out⟩
    cases key : c.key with
    | none =>
      exact .inl ⟨fun i eq => by contradiction,out⟩
    | some i =>
      have hx := h i key
      rcases List.mem_append.mp hx with ring|core
      · exact .inr ⟨i,rfl,ring⟩
      · exact .inl ⟨fun j eq => by cases eq; exact core,out⟩

theorem own_iff_piece_off (off : offRings G L x) :
    x ∈ c.own ↔ x ∈ piece D c := by
  refine ⟨fun h => own_subset_piece h,?_⟩
  intro mem
  rcases List.mem_append.mp mem with own|boundary
  · exact own
  obtain ⟨i,_,ring⟩ := mem_parentRing.mp boundary
  exact (off _ i.property (by rwa [d.boundary] at ring)).elim

theorem parent_owns_ring (hc : c ∈ cs) {i : Label L} (kid : i ∈ c.kids) (ring : x ∈ D.border i) :
    x ∈ c.own := by
  let desc := d.direct c hc
  have child := (desc.1 i).mp kid
  have closed := D.ring_sub i ring
  apply (own_iff desc).mpr
  constructor
  · intro p key
    have below : D.below i p := by simpa [Regions.under,key] using child.1
    exact below closed
  · intro j mem h
    by_cases same : i = j
    · subst j
      exact D.separate i x ring h
    · have other := (desc.1 j).mp mem
      have dis := ((d.nested i j same).resolve_left (child.2 j other.1)).resolve_left (other.2 i child.1)
      exact dis x closed (D.core_sub j h)

theorem ring_mem_piece (cuts : ∀ i : Label L, Cut G root i.val) (apart : Apart G L)
    (hc : c ∈ cs) {i : Label L} (ring : x ∈ D.border i) :
    x ∈ piece D c ↔ c.key = some i ∨ i ∈ c.kids := by
  obtain ⟨a,ha⟩ := (cuts i).cycle.nonempty
  obtain ⟨e⟩ := d.ring_incidence cuts apart i ha
  constructor
  · intro mem
    rcases List.mem_append.mp mem with own|outer
    · have pOwn := d.parent_owns_ring e.parent_mem e.parent_kid ring
      have eq := d.unique_own hc e.parent_mem own pOwn
      exact .inr (eq.symm ▸ e.parent_kid)
    · obtain ⟨j,key,ringJ⟩ := mem_parentRing.mp outer
      have same : i = j := by
        apply Classical.byContradiction
        intro h
        exact labels_disjoint apart h x (by rwa [d.boundary] at ring) (by rwa [d.boundary] at ringJ)
      exact .inl (same.symm ▸ key)
  · rintro (key|kid)
    · exact List.mem_append_right _ (mem_parentRing.mpr ⟨i,key,ring⟩)
    · exact own_subset_piece (d.parent_owns_ring hc kid ring)

theorem piece_pair (cuts : ∀ i : Label L, Cut G root i.val) (apart : Apart G L)
    {i : Label L} {a : Dart e} (r : RingIncidence (D:=D) cs (cuts i) a)
    (hc : c ∈ cs) (ring : x ∈ D.border i) :
    x ∈ piece D c ↔ c = r.child ∨ c = r.parent := by
  rw [d.ring_mem_piece cuts apart hc ring]
  constructor
  · rintro (key|kid)
    · exact .inl (r.unique_child _ hc key)
    · exact .inr (r.unique_parent _ hc kid)
  · rintro (rfl|rfl)
    · exact .inl r.child_key
    · exact .inr r.parent_kid

theorem piece_nonboundary (t : G.Triangulated) (cuts : ∀ i : Label L, Cut G root i.val)
    (apart : Apart G L) (hc : c ∈ cs) : ∃ z ∈ piece D c, offRings G L z := by
  obtain ⟨z,mem,off,_,_⟩ := d.cell_representative t (cuts_obstructing cuts) (cuts_chordless cuts) apart hc
  exact ⟨z,own_subset_piece mem,off⟩

theorem piece_connected (t : G.Triangulated) (cuts : ∀ i : Label L, Cut G root i.val)
    (apart : Apart G L) (hc : c ∈ cs) : Connected G.H (· ∈ piece D c) := by
  obtain ⟨z,hz,offZ,comp⟩ := d.cell_component t (cuts_obstructing cuts) (cuts_chordless cuts) apart hc
  have connects (u) (own : u ∈ c.own) (off : offRings G L u) : Inside G.H (· ∈ piece D c) z u :=
    path_in_component ((comp u).mp ⟨own,off⟩) (.stay offZ)
      (fun v path => own_subset_piece ((comp v).mpr path).1)
  have all (u) (mem : u ∈ piece D c) : Inside G.H (· ∈ piece D c) z u := by
    by_cases h : offRings G L u
    · exact connects u ((d.own_iff_piece_off h).mpr mem) h
    · obtain ⟨i,ring⟩ := Classical.byContradiction (fun no => h (off_iff_no_ring.mpr no))
      obtain ⟨a,ha⟩ := (cuts i).cycle.nonempty
      obtain ⟨r⟩ := d.ring_incidence cuts apart i ha
      have border : u ∈ D.border i := by rwa [d.boundary]
      have near := r.ring_vertex_neighbors apart ha ring
      have e : ∃ y ∈ c.own, offRings G L y ∧ G.H u y := by
        rcases (d.piece_pair cuts apart r hc border).mp mem with eq|eq
        · rw [eq]
          exact near.1
        · rw [eq]
          exact near.2
      obtain ⟨y,own,off,edge⟩ := e
      exact (connects y own off).trans (.edge (reverse_adj edge) (own_subset_piece own) mem)
  exact fun u v hu hv => (all u hu).rev.trans (all v hv)

/-- Different pieces meet precisely on the ring joining their two cells. -/
theorem piece_intersection_iff (cuts : ∀ i : Label L, Cut G root i.val) (apart : Apart G L)
    (hc : c ∈ cs) (hp : p ∈ cs) (ne : c ≠ p) :
    (x ∈ piece D c ∧ x ∈ piece D p) ↔ ∃ i, x ∈ D.border i ∧ SharedRing c p i := by
  constructor
  · rintro ⟨ownC,ownP⟩
    have no : ¬ offRings G L x := fun h => ne (d.unique_own hc hp
      ((d.own_iff_piece_off h).mpr ownC) ((d.own_iff_piece_off h).mpr ownP))
    obtain ⟨i,ring⟩ := Classical.byContradiction (fun h => no (off_iff_no_ring.mpr h))
    have border : x ∈ D.border i := by rwa [d.boundary]
    obtain ⟨a,ha⟩ := (cuts i).cycle.nonempty
    obtain ⟨e⟩ := d.ring_incidence cuts apart i ha
    have left := (d.piece_pair cuts apart e hc border).mp ownC
    have right := (d.piece_pair cuts apart e hp border).mp ownP
    refine ⟨i,border,?_⟩
    rcases left with l|l <;> rcases right with r|r
    · exact (ne (l.trans r.symm)).elim
    · exact .inl ⟨l.symm ▸ e.child_key,r.symm ▸ e.parent_kid⟩
    · exact .inr ⟨r.symm ▸ e.child_key,l.symm ▸ e.parent_kid⟩
    · exact (ne (l.trans r.symm)).elim
  · rintro ⟨i,ring,shared⟩
    have l := d.ring_mem_piece cuts apart hc ring
    have r := d.ring_mem_piece cuts apart hp ring
    rcases shared with ⟨key,kid⟩|⟨key,kid⟩
    · exact ⟨l.mpr (.inl key),r.mpr (.inr kid)⟩
    · exact ⟨l.mpr (.inr kid),r.mpr (.inl key)⟩

theorem shared_ring_unique (hc : c ∈ cs) (hp : p ∈ cs) {i j : Label L}
    (hi : SharedRing c p i) (hj : SharedRing c p j) : i = j := by
  have ancestry {c : Part n L} (hc : c ∈ cs) {i j : Label L}
      (key : c.key = some i) (kid : j ∈ c.kids) : D.below j i := by
    simpa [Regions.under,key] using ((d.direct c hc).1 j |>.mp kid).1
  rcases hi with ⟨l,k⟩|⟨l,k⟩ <;> rcases hj with ⟨r,m⟩|⟨r,m⟩
  · exact Option.some.inj (l.symm.trans r)
  · exact (D.irrefl i (D.trans (ancestry hp r k) (ancestry hc l m))).elim
  · exact (D.irrefl i (D.trans (ancestry hc r k) (ancestry hp l m))).elim
  · exact Option.some.inj (l.symm.trans r)

theorem ring_edge_pieces (cuts : ∀ i : Label L, Cut G root i.val) (apart : Apart G L)
    {i : Label L} {a : Dart e} (on : a ∈ i.val ∨ rev a ∈ i.val) (hc : c ∈ cs) :
    Covers G D c a ↔ c.key = some i ∨ i ∈ c.kids := by
  have cy := (cuts i).cycle
  have ring : G.tail a ∈ D.border i ∧ G.head a ∈ D.border i := by
    rw [d.boundary]
    rcases on with h|h
    · exact ⟨List.mem_map_of_mem h,cy.head_on h⟩
    · exact ⟨by simpa only [head,rev_rev] using cy.head_on h,List.mem_map_of_mem h⟩
  exact ⟨fun h => (d.ring_mem_piece cuts apart hc ring.1).mp h.1,
    fun h => ⟨(d.ring_mem_piece cuts apart hc ring.1).mpr h,
      (d.ring_mem_piece cuts apart hc ring.2).mpr h⟩⟩

theorem ring_edge_two_pieces (cuts : ∀ i : Label L, Cut G root i.val) (apart : Apart G L)
    {i : Label L} {a : Dart e} (on : a ∈ i.val ∨ rev a ∈ i.val) :
    ∃ child ∈ cs, ∃ parent ∈ cs, child ≠ parent ∧ child.key = some i ∧ i ∈ parent.kids ∧
      ∀ c ∈ cs, Covers G D c a ↔ c = child ∨ c = parent := by
  obtain ⟨b,hb⟩ := (cuts i).cycle.nonempty
  obtain ⟨r⟩ := d.ring_incidence cuts apart i hb
  refine ⟨r.child,r.child_mem,r.parent,r.parent_mem,r.distinct,r.child_key,r.parent_kid,?_⟩
  intro c hc
  rw [d.ring_edge_pieces cuts apart on hc]
  constructor
  · rintro (key|kid)
    · exact .inl (r.unique_child _ hc key)
    · exact .inr (r.unique_parent _ hc kid)
  · rintro (rfl|rfl)
    · exact .inl r.child_key
    · exact .inr r.parent_kid

private theorem boundary_edge_owner (cuts : ∀ i : Label L, Cut G root i.val) (apart : Apart G L)
    {i : Label L} (ring : x ∈ i.val.map G.tail) (off : offRings G L y) (edge : G.H x y) :
    ∃ c ∈ cs, x ∈ piece D c ∧ y ∈ piece D c ∧ ∀ p ∈ cs, y ∈ piece D p → p = c := by
  obtain ⟨b,hb⟩ := (cuts i).cycle.nonempty
  obtain ⟨r⟩ := d.ring_incidence cuts apart i hb
  have inc : Incident G L i y := ⟨x,ring,y,edge,.stay off⟩
  have choose : ∃ c ∈ cs, (c.key = some i ∨ i ∈ c.kids) ∧ y ∈ c.own := by
    rcases ((r.incident_iff_cell apart hb).mp inc).1 with h|h
    · exact ⟨r.child,r.child_mem,.inl r.child_key,h⟩
    · exact ⟨r.parent,r.parent_mem,.inr r.parent_kid,h⟩
  obtain ⟨c,hc,among,own⟩ := choose
  refine ⟨c,hc,(d.ring_mem_piece cuts apart hc (by rwa [d.boundary])).mpr among,own_subset_piece own,?_⟩
  exact fun p hp m => d.unique_own hp hc ((d.own_iff_piece_off off).mpr m) own

/-- An edge away from the ring edges belongs to a unique piece. -/
theorem edge_piece_unique (t : G.Triangulated) (cuts : ∀ i : Label L, Cut G root i.val)
    (apart : Apart G L) {a : Dart e} (other : ¬∃ i : Label L, a ∈ i.val ∨ rev a ∈ i.val) :
    ∃ c ∈ cs, Covers G D c a ∧ ∀ p ∈ cs, Covers G D p a → p = c := by
  have edge : G.H (G.tail a) (G.head a) := ⟨a,rfl,rfl⟩
  by_cases hx : offRings G L (G.tail a)
  · by_cases hy : offRings G L (G.head a)
    · obtain ⟨c,hc,own,_,comp⟩ := d.component_cell t (cuts_obstructing cuts) (cuts_chordless cuts) apart hx
      have ownY := ((comp _).mpr (.edge edge hx hy)).1
      exact ⟨c,hc,⟨own_subset_piece own,own_subset_piece ownY⟩,fun p hp m =>
        d.unique_own hp hc ((d.own_iff_piece_off hx).mpr m.1) own⟩
    · obtain ⟨i,hy⟩ := Classical.byContradiction (fun h => hy (off_iff_no_ring.mpr h))
      obtain ⟨c,hc,hy,hx,unique⟩ := d.boundary_edge_owner cuts apart hy hx (reverse_adj edge)
      exact ⟨c,hc,⟨hx,hy⟩,fun p hp m => unique p hp m.1⟩
  · obtain ⟨i,hx⟩ := Classical.byContradiction (fun h => hx (off_iff_no_ring.mpr h))
    by_cases hy : offRings G L (G.head a)
    · obtain ⟨c,hc,hx,hy,unique⟩ := d.boundary_edge_owner cuts apart hx hy edge
      exact ⟨c,hc,⟨hx,hy⟩,fun p hp m => unique p hp m.2⟩
    · obtain ⟨j,hy⟩ := Classical.byContradiction (fun h => hy (off_iff_no_ring.mpr h))
      by_cases same : i = j
      · subst j
        exact (other ⟨i,(cuts i).chordless a hx hy⟩).elim
      · exact (labels_no_edge apart same hx hy edge).elim

/-- Every original edge is covered. Exactly the edges on a ring have
two covering pieces, which are the two cells incident to that ring. -/
theorem edge_pieces (t : G.Triangulated) (cuts : ∀ i : Label L, Cut G root i.val)
    (apart : Apart G L) (a : Dart e) :
    (∃ i : Label L, (a ∈ i.val ∨ rev a ∈ i.val) ∧
      ∃ child ∈ cs, ∃ parent ∈ cs, child ≠ parent ∧ child.key = some i ∧ i ∈ parent.kids ∧
        ∀ c ∈ cs, Covers G D c a ↔ c = child ∨ c = parent) ∨
    (¬(∃ i : Label L, a ∈ i.val ∨ rev a ∈ i.val) ∧
      ∃ c ∈ cs, Covers G D c a ∧ ∀ p ∈ cs, Covers G D p a → p = c) := by
  by_cases on : ∃ i : Label L, a ∈ i.val ∨ rev a ∈ i.val
  · obtain ⟨i,h⟩ := on
    exact .inl ⟨i,h,d.ring_edge_two_pieces cuts apart h⟩
  · exact .inr ⟨on,d.edge_piece_unique t cuts apart on⟩

end Decomposition
end DFlat.Plane.Rotation.Laminar
