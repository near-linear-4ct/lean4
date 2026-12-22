import DFlat.Plane.CutDetour

/-! Once the rings are erased, a ring joins two components. The opposite
vertices of either directed dart on that ring name those components. -/
namespace DFlat.Plane.Rotation
open Outside
variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}

namespace Sides
variable {s : G.Sides ds}

/-- The face at a boundary edge has an off-ring third vertex on any
occupied side. A face made only of ring vertices would be isolated in
the dual graph of that side. -/
theorem opposite_off (t : G.Triangulated) (cy : G.Cycle ds) (free : G.Chordless ds) (ex : s.Exact)
    {q : Bool} (occ : s.occupied q) {d : Dart e} (on : s.on q d)
    (tail : G.tail d ∈ ds.map G.tail) (head : G.head d ∈ ds.map G.tail) :
    G.off ds (G.opposite d) := by
  intro third
  have triangle (a : Dart e) (walk : Orbit G.step d a) :
      a = d ∨ a = G.step d ∨ a = G.step (G.step d) := by
    induction walk with
    | refl => exact .inl rfl
    | next _ ih =>
      rcases ih with rfl|rfl|rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
      · exact .inl (t.tri _)
  have ring (a : Dart e) (h : G.face a = G.face d) : G.tail a ∈ ds.map G.tail := by
    rcases triangle a (G.faceCycle d a h.symm) with rfl|rfl|rfl
    · exact tail
    · rwa [G.follows]
    · rwa [G.follows]
  have cut (a : Dart e) (h : G.face a = G.face d) :
      s.faceColor (G.face a) ≠ s.faceColor (G.face (rev a)) := by
    have endOn := ring (G.step a) ((G.stays a).trans h)
    rw [G.follows] at endOn
    exact (ex a).mpr (free a (ring a h) endOn)
  let flag := fun i => decide (i = G.face d)
  have side : ∀ a b : Bool, a ≠ !b ↔ a = b := by decide
  have same (a : Dart e) (ha : s.faceColor (G.face a) ≠ !q)
      (hb : s.faceColor (G.face (rev a)) ≠ !q) : flag (G.face a) = flag (G.face (rev a)) := by
    have eq := ((side _ _).mp ha).trans ((side _ _).mp hb).symm
    have l : G.face a ≠ G.face d := fun h => cut a h eq
    have r : G.face (rev a) ≠ G.face d :=
      fun h => cut (rev a) h (by simpa only [rev_rev] using eq.symm)
    simp [flag,l,r]
  obtain ⟨z,hinside,x,_,edge⟩ := Sides.near_nonempty t cy free ex occ
  obtain ⟨a,tailA,_⟩ := reverse_adj edge
  obtain ⟨off,color⟩ := s.mem_inside.mp hinside
  have nonRing : G.off ds (G.tail a) := tailA.symm ▸ off
  have onA : s.on q a := (s.at_tail a nonRing).symm.trans ((congrArg s.side tailA).trans color)
  have neq : G.face a ≠ G.face d := fun h => nonRing (ring a h)
  have eq := Sides.constant ex cy (!q) flag same ((side _ _).mpr on) ((side _ _).mpr onA)
  simp [flag,neq] at eq

end Sides

namespace Laminar
open Structure Recurrence.Tree
variable {L : List (List (Dart e))} {root u v : Fin (n+1)} {i : Label L}

/-- Reachability in the graph obtained by erasing all ring vertices. -/
abbrev Component (G : Rotation n e f) (L : List (List (Dart e))) (u v : Fin (n+1)) : Prop :=
  Inside G.H (offRings G L) u v

theorem Component.ends (p : Component G L u v) : offRings G L u ∧ offRings G L v := by
  induction p with
  | stay h => exact ⟨h,h⟩
  | edge _ l r => exact ⟨l,r⟩
  | rev _ ih => exact ih.symm
  | trans _ _ l r => exact ⟨l.1,r.2⟩

/-- A component touches a ring if one of its vertices has an edge to
a vertex of the ring. The witness can be anywhere in the component. -/
def Incident (G : Rotation n e f) (L : List (List (Dart e))) (i : Label L) (u : Fin (n+1)) :
    Prop :=
  ∃ x ∈ i.val.map G.tail, ∃ y, G.H x y ∧ Component G L y u

private theorem map_inside {A B : Fin (n+1) → Prop} (sub : ∀ x, A x → B x)
    (p : Inside G.H A u v) : Inside G.H B u v := by
  induction p with
  | stay h => exact .stay (sub _ h)
  | edge e l r => exact .edge e (sub _ l) (sub _ r)
  | rev _ ih => exact ih.rev
  | trans _ _ l r => exact l.trans r

namespace Cut
variable (a : Cut G root i.val) {d : Dart e}

theorem flank_near (hd : d ∈ i.val) (q : Bool) : a.sides.near q (flank G q d) := by
  have tail : G.tail d ∈ i.val.map G.tail := List.mem_map_of_mem hd
  have head := a.cycle.head_on hd
  have off : G.off i.val (flank G q d) := by
    cases q
    · exact a.sides.opposite_off a.tri a.cycle a.chordless a.exactCut (a.occupied false)
        (d:=rev d) (a.sides.against d hd) head (by simpa only [Rotation.head,rev_rev] using tail)
    · exact a.sides.opposite_off a.tri a.cycle a.chordless a.exactCut (a.occupied true)
        (a.sides.along d hd) tail head
  exact ⟨a.sides.mem_inside.mpr (onSide_of a.sides q hd off),_,tail,
    (at_edge a.tri q (d:=d) rfl rfl).2.2.1⟩

theorem near_offRings (apart : Apart G L) {q : Bool} (h : a.sides.near q u) :
    offRings G L u := by
  obtain ⟨z,hz,edge⟩ := h.2
  intro ds mem
  by_cases same : ds = i.val
  · subst ds
    exact (a.sides.mem_inside.mp h.1).1
  · exact fun hu => labels_no_edge apart
      (i:=i) (j:=⟨ds,mem⟩) (fun e => same (congrArg Subtype.val e).symm) hz hu edge

include a in
theorem flank_offRings (apart : Apart G L) (hd : d ∈ i.val) (q : Bool) :
    offRings G L (flank G q d) := a.near_offRings apart (a.flank_near hd q)

theorem near_component (apart : Apart G L) {q : Bool} (hu : a.sides.near q u) (hv : a.sides.near q v) :
    Component G L u v :=
  map_inside (fun _ => a.near_offRings apart)
    (Sides.near_connected a.tri a.cycle a.chordless a.exactCut (a.occupied q) u v hu hv)

theorem component_side (p : Component G L u v) : a.sides.side u = a.sides.side v :=
  a.sides.path (map_inside (fun _ h => h _ i.property) p)

include a in
theorem flanks_disconnected (hd : d ∈ i.val) :
    ¬ Component G L (flank G true d) (flank G false d) := by
  intro p
  have eq := a.component_side p
  rw [(a.sides.mem_inside.mp (a.flank_near hd true).1).2,
    (a.sides.mem_inside.mp (a.flank_near hd false).1).2] at eq
  contradiction

include a in
/-- Every vertex on the ring has a neighbor in the component of the
specified flank, on either side. -/
theorem flank_neighbor (apart : Apart G L) (hd : d ∈ i.val) (q : Bool)
    {x : Fin (n+1)} (hx : x ∈ i.val.map G.tail) :
    ∃ z, G.H x z ∧ Component G L (flank G q d) z := by
  obtain ⟨b,hb,tail⟩ := List.mem_map.mp hx
  exact ⟨flank G q b,(at_edge a.tri q tail rfl).2.2.1,
    a.near_component apart (a.flank_near hd q) (a.flank_near hb q)⟩

theorem edge_lands (apart : Apart G L) (hd : d ∈ i.val)
    {x y : Fin (n+1)} (hx : x ∈ i.val.map G.tail) (hy : offRings G L y) (edge : G.H x y) :
    Component G L (flank G (a.sides.side y) d) y :=
  a.near_component apart (a.flank_near hd _) ⟨a.sides.mem_inside.mpr ⟨hy _ i.property,rfl⟩,x,hx,edge⟩

include a in
/-- The two flank vertices give exactly the components incident to the
ring. They are in different components by `flanks_disconnected`. -/
theorem incident_iff (apart : Apart G L) (hd : d ∈ i.val) :
    Incident G L i u ↔ ∃ q : Bool, Component G L (flank G q d) u := by
  constructor
  · rintro ⟨x,hx,y,edge,path⟩
    exact ⟨a.sides.side y,(a.edge_lands apart hd hx path.ends.1 edge).trans path⟩
  · rintro ⟨q,path⟩
    exact ⟨G.tail d,List.mem_map_of_mem hd,flank G q d,(at_edge a.tri q rfl rfl).2.2.1,path⟩

end Cut

/-- Build the cells for any chosen common outside vertex and cuts rooted
there. No choice of a particular outside vertex is needed. -/
theorem decompose_of_cuts (cuts : ∀ i : Label L, Cut G root i.val) (apart : Apart G L) :
    ∃ D cs, Decomposition G L root D cs := by
  let D := regions cuts
  have obs (ds : List (Dart e)) (h : ds ∈ L) : G.Obstructing ds :=
    let a := cuts ⟨ds,h⟩
    ⟨a.cycle,a.size,a.sides,a.exactCut,a.occupied⟩
  obtain ⟨cs,h,vertices,kids,desc⟩ :=
    D.build (nesting cuts apart) (List.finRange (n+1)) List.mem_finRange (List.nodup_finRange _)
      (L.attach.length+1) none L.attach (by omega) (labels_nodup obs apart) (fun a => by simp [Regions.under])
  have cnt := h.length
  rw [kids.length_eq,List.length_attach] at cnt
  exact ⟨D,cs,fun ds h => (cuts ⟨ds,h⟩).root,rim_kind cuts,fun _ => rfl,
    core_iff cuts,nesting cuts apart,h,desc,vertices,kids,cnt⟩

theorem decompose_at (t : G.Triangulated) (obs : ∀ ds ∈ L, G.Obstructing ds)
    (free : ∀ ds ∈ L, G.Chordless ds) (apart : Apart G L) (off : offRings G L root) :
    ∃ D cs, Decomposition G L root D cs :=
  decompose_of_cuts (fun i => make t (obs _ i.property) (free _ i.property) (off _ i.property)) apart

private theorem todo_cell {α β : Type} {rim : β → Recurrence.Rim}
    {todo : List (Option β)} {cs : List (Cell α β)} {key : Option β}
    (layout : Layout rim todo cs) (mem : key ∈ todo) : ∃ c ∈ cs, c.key = key := by
  induction layout with
  | nil => simp at mem
  | cons _ _ ih =>
    rcases List.mem_cons.mp mem with eq|rest
    · exact ⟨_,List.mem_cons_self,eq.symm⟩
    · obtain ⟨c,h,k⟩ := ih (List.mem_append_right _ rest)
      exact ⟨c,List.mem_cons_of_mem _ h,k⟩

private theorem kid_cell {α β : Type} {rim : β → Recurrence.Rim}
    {todo : List (Option β)} {cs : List (Cell α β)} {i : β}
    (layout : Layout rim todo cs) (mem : i ∈ cs.flatMap Cell.kids) : ∃ c ∈ cs, c.key = some i := by
  induction layout with
  | nil => simp at mem
  | cons _ rest ih =>
    rw [List.flatMap_cons,List.mem_append] at mem
    obtain ⟨c,h,k⟩ := mem.elim
      (fun first => todo_cell rest (List.mem_append_left _ (List.mem_map_of_mem first))) ih
    exact ⟨c,List.mem_cons_of_mem _ h,k⟩

private theorem unique_owner {α β : Type} {cs : List (Cell α β)} {c p : Cell α β} {z : α}
    (nd : (cs.flatMap Cell.own).Nodup) (hc : c ∈ cs) (hp : p ∈ cs)
    (hz : z ∈ c.own) (hw : z ∈ p.own) : c = p := by
  induction cs with
  | nil => simp at hc
  | cons x xs ih =>
    rw [List.flatMap_cons] at nd
    obtain ⟨_,tail,dis⟩ := List.nodup_append.mp nd
    rcases List.mem_cons.mp hc with rfl|hcs
    · rcases List.mem_cons.mp hp with rfl|hps
      · rfl
      · exact (dis z hz z (List.mem_flatMap.mpr ⟨p,hps,hw⟩) rfl).elim
    · rcases List.mem_cons.mp hp with rfl|hps
      · exact (dis z hw z (List.mem_flatMap.mpr ⟨c,hcs,hz⟩) rfl).elim
      · exact ih tail hcs hps

private theorem owned_iff {D : Domains n L} {c : Part n L} {z : Fin (n+1)}
    (desc : D.Describes (List.finRange (n+1)) c) :
    z ∈ c.own ↔ (∀ p, c.key = some p → z ∈ D.core p) ∧ ∀ p ∈ c.kids, z ∉ D.core p := by
  rw [desc.2,D.remainder_mem]
  have domain : z ∈ D.domain c.key (List.finRange (n+1)) ↔ ∀ p, c.key = some p → z ∈ D.core p := by
    cases c.key <;> simp [Regions.domain]
  rw [domain]

namespace Decomposition
variable {D : Domains n L} {cs : List (Part n L)} (dec : Decomposition G L root D cs)
include dec

/-- On any other ring's cut, an unmarked neighbor of the ring sees the
same side as the adjacent boundary vertex. -/
theorem core_at_ring_neighbor (apart : Apart G L) {j : Label L} (ne : i ≠ j)
    {x z : Fin (n+1)} (hx : x ∈ i.val.map G.tail) (hz : offRings G L z) (edge : G.H x z) :
    z ∈ D.core j ↔ x ∈ D.core j := by
  have offX : G.off j.val x := fun m => labels_disjoint apart ne x hx m
  have offZ := hz j.val j.property
  have p : Inside G.H (G.off j.val) x z := .edge edge offX offZ
  rw [dec.interior,dec.interior]
  simp only [offX,offZ,true_and]
  exact ⟨fun nz px => nz (px.trans p),fun nx pz => nx (pz.trans p.rev)⟩

theorem child_flank_mem (a : Cut G root i.val) (apart : Apart G L) {d : Dart e} (hd : d ∈ i.val)
    {c : Part n L} (hc : c ∈ cs) (key : c.key = some i) : flank G a.away d ∈ c.own := by
  let z := flank G a.away d
  let x := G.tail d
  have core : z ∈ D.core i := (dec.core_iff_cut_open a _).mpr ((a.open_iff _).mpr (a.flank_near hd _).1)
  have hx : x ∈ i.val.map G.tail := List.mem_map_of_mem hd
  have border : x ∈ D.border i := by rwa [dec.boundary]
  have off := a.flank_offRings apart hd a.away
  have edge : G.H x z := (at_edge a.tri a.away (d:=d) rfl rfl).2.2.1
  have desc := dec.direct c hc
  apply (owned_iff desc).mpr
  constructor
  · intro p h
    rw [key] at h
    cases h
    exact core
  · intro j mem h
    have below : D.below j i := by simpa [Regions.under,key] using ((desc.1 _).mp mem).1
    have ne : i ≠ j := fun eq => D.irrefl i (eq.symm ▸ below)
    have bad := (dec.core_at_ring_neighbor apart ne hx off edge).mp h
    exact D.separate i x border (below (D.core_sub _ bad))

theorem parent_flank_mem (a : Cut G root i.val) (apart : Apart G L) {d : Dart e} (hd : d ∈ i.val)
    {c : Part n L} (hc : c ∈ cs) (kid : i ∈ c.kids) : flank G (a.sides.side root) d ∈ c.own := by
  let q := a.sides.side root
  let z := flank G q d
  let x := G.tail d
  have hx : x ∈ i.val.map G.tail := List.mem_map_of_mem hd
  have border : x ∈ D.border i := by rwa [dec.boundary]
  have closed := D.ring_sub i border
  have off := a.flank_offRings apart hd q
  have edge : G.H x z := (at_edge a.tri q (d:=d) rfl rfl).2.2.1
  have desc := dec.direct c hc
  have child := (desc.1 i).mp kid
  apply (owned_iff desc).mpr
  constructor
  · intro p key
    have below : D.below i p := by simpa [Regions.under,key] using child.1
    have ne : i ≠ p := fun eq => D.irrefl i (eq.symm ▸ below)
    exact (dec.core_at_ring_neighbor apart ne hx off edge).mpr (below closed)
  · intro j mem hj
    by_cases same : i = j
    · subst j
      have away := ((dec.core_iff_cut_open a z).mp hj).2
      have near := (a.sides.mem_inside.mp (a.flank_near hd q).1).2
      exact (show ∀ b : Bool, b ≠ !b by decide) q (near.symm.trans away)
    · have other := (desc.1 j).mp mem
      have dis := ((dec.nested i j same).resolve_left (child.2 j other.1)).resolve_left (other.2 i child.1)
      exact dis x closed (D.core_sub j ((dec.core_at_ring_neighbor apart same hx off edge).mp hj))

theorem root_component (t : G.Triangulated) (obs : ∀ ds ∈ L, G.Obstructing ds)
    (free : ∀ ds ∈ L, G.Chordless ds) (apart : Apart G L) :
    ∃ c ∈ cs, c.key = none ∧
      ∀ z, z ∈ c.own ∧ offRings G L z ↔ Component G L root z := by
  obtain ⟨c,hc,key⟩ := todo_cell dec.preorder (List.mem_cons_self : none ∈ [none])
  have own : root ∈ c.own := by
    apply (owned_iff (dec.direct c hc)).mpr
    refine ⟨?_,?_⟩
    · intro p h
      rw [key] at h
      contradiction
    · intro i _ core
      exact ((dec.interior i root).mp core).2 (.stay (dec.off _ i.property))
  exact ⟨c,hc,key,fun _ => dec.cell_iff_component t obs free apart hc own dec.off⟩

theorem component_cell (t : G.Triangulated) (obs : ∀ ds ∈ L, G.Obstructing ds)
    (free : ∀ ds ∈ L, G.Chordless ds) (apart : Apart G L) (off : offRings G L u) :
    ∃ c ∈ cs, u ∈ c.own ∧ (∀ p ∈ cs, u ∈ p.own → p = c) ∧
      ∀ z, z ∈ c.own ∧ offRings G L z ↔ Component G L u z := by
  have mem := dec.vertices.mem_iff.mpr (List.mem_finRange u)
  obtain ⟨c,hc,own⟩ := List.mem_flatMap.mp mem
  have nd := dec.vertices.nodup_iff.mpr (List.nodup_finRange _)
  exact ⟨c,hc,own,fun _ hp hpv => unique_owner nd hp hc hpv own,
    fun _ => dec.cell_iff_component t obs free apart hc own off⟩

end Decomposition

/-- The oriented edge of the component tree carried by one ring. Its
incident components are named by the two flank vertices. -/
structure RingIncidence {D : Domains n L} (cs : List (Part n L))
    (a : Cut G root i.val) (d : Dart e) where
  child : Part n L
  parent : Part n L
  child_mem : child ∈ cs
  parent_mem : parent ∈ cs
  child_key : child.key = some i
  parent_kid : i ∈ parent.kids
  parent_key : ∀ p, parent.key = some p → D.below i p
  distinct : child ≠ parent
  unique_child : ∀ c ∈ cs, c.key = some i → c = child
  unique_parent : ∀ c ∈ cs, i ∈ c.kids → c = parent
  child_component : ∀ z, z ∈ child.own ∧ offRings G L z ↔ Component G L (flank G a.away d) z
  parent_component : ∀ z, z ∈ parent.own ∧ offRings G L z ↔ Component G L (flank G (a.sides.side root) d) z

namespace RingIncidence
variable {D : Domains n L} {cs : List (Part n L)} {a : Cut G root i.val} {d : Dart e}
    (s : RingIncidence (D:=D) cs a d)

theorem incident_iff_cell (apart : Apart G L) (hd : d ∈ i.val) :
    Incident G L i u ↔ (u ∈ s.child.own ∨ u ∈ s.parent.own) ∧ offRings G L u := by
  rw [a.incident_iff apart hd]
  constructor
  · rintro ⟨q,path⟩
    have side : q = a.away ∨ q = a.sides.side root :=
      (show ∀ x y : Bool, x = !y ∨ x = y by decide) _ _
    rcases side with rfl|rfl
    · exact ⟨.inl ((s.child_component u).mpr path).1,path.ends.2⟩
    · exact ⟨.inr ((s.parent_component u).mpr path).1,path.ends.2⟩
  · rintro ⟨h|h,off⟩
    · exact ⟨a.away,(s.child_component u).mp ⟨h,off⟩⟩
    · exact ⟨a.sides.side root,(s.parent_component u).mp ⟨h,off⟩⟩

theorem ring_vertex_neighbors (apart : Apart G L) (hd : d ∈ i.val) {x : Fin (n+1)}
    (hx : x ∈ i.val.map G.tail) :
    (∃ z ∈ s.child.own, offRings G L z ∧ G.H x z) ∧
      ∃ z ∈ s.parent.own, offRings G L z ∧ G.H x z := by
  obtain ⟨y,edgeY,cy⟩ := a.flank_neighbor apart hd a.away hx
  obtain ⟨z,edgeZ,cz⟩ := a.flank_neighbor apart hd (a.sides.side root) hx
  exact ⟨⟨y,((s.child_component y).mpr cy).1,cy.ends.2,edgeY⟩,
    ⟨z,((s.parent_component z).mpr cz).1,cz.ends.2,edgeZ⟩⟩

end RingIncidence

theorem Decomposition.ring_incidence {D : Domains n L} {cs : List (Part n L)}
    (dec : Decomposition G L root D cs) (cuts : ∀ i : Label L, Cut G root i.val) (apart : Apart G L)
    (i : Label L) {d : Dart e} (hd : d ∈ i.val) : Nonempty (RingIncidence (D:=D) cs (cuts i) d) := by
  let a := cuts i
  have mem : i ∈ cs.flatMap Cell.kids := dec.children.mem_iff.mpr (List.mem_attach _ _)
  obtain ⟨p,hp,kid⟩ := List.mem_flatMap.mp mem
  obtain ⟨c,hc,key⟩ := kid_cell dec.preorder mem
  have pMem := dec.parent_flank_mem a apart hd hp kid
  have cMem := dec.child_flank_mem a apart hd hc key
  have nd := dec.vertices.nodup_iff.mpr (List.nodup_finRange _)
  have obs (ds : List (Dart e)) (h : ds ∈ L) : G.Obstructing ds :=
    let b := cuts ⟨ds,h⟩
    ⟨b.cycle,b.size,b.sides,b.exactCut,b.occupied⟩
  have free (ds : List (Dart e)) (h : ds ∈ L) : G.Chordless ds := (cuts ⟨ds,h⟩).chordless
  refine ⟨⟨c,p,hc,hp,key,kid,?_,?_,?_,?_,?_,?_⟩⟩
  · intro j eq
    simpa [Regions.under,eq] using ((dec.direct p hp).1 i |>.mp kid).1
  · intro eq
    subst p
    have under := ((dec.direct c hc).1 i |>.mp kid).1
    rw [key] at under
    exact D.irrefl i under
  · exact fun _ hb kb => unique_owner nd hb hc (dec.child_flank_mem a apart hd hb kb) cMem
  · exact fun _ hb ib => unique_owner nd hb hp (dec.parent_flank_mem a apart hd hb ib) pMem
  · exact fun _ => dec.cell_iff_component a.tri obs free apart hc cMem (a.flank_offRings apart hd a.away)
  · exact fun _ => dec.cell_iff_component a.tri obs free apart hp pMem (a.flank_offRings apart hd (a.sides.side root))

end Laminar
end DFlat.Plane.Rotation
