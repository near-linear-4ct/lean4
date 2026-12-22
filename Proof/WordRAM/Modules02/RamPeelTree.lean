import RamPeel
import RamTreeEdges
import RamRingComponents

/-! Convert the two endpoint words of every ring into a rooted tree on
component labels. The orientation and depths witness the tree and do not
need to be stored by the leaf-peeling machine. -/
namespace DFlat.Ram.Peel
open GraphMinor.Compute Plane Plane.Rotation Plane.Rotation.Laminar
open Outside Recurrence.Tree Structure Classical
variable {n e f : ℕ} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
  {root : Fin (n+1)} {s labelsState : State}

/-- The original endpoint order is retained in the two physical arrays. -/
structure TreeAt {N m : ℕ} (T : Tree N m) (s : State) where
  left : Fin m → Fin N
  right : Fin m → Fin N
  leftLength : (s.arrs 604).length = m
  rightLength : (s.arrs 605).length = m
  edgeData : ∀ i : Fin m, (s.arrs 604)[i.val]? = some (left i).val ∧
    (s.arrs 605)[i.val]? = some (right i).val
  orientation : ∀ i : Fin m, (left i = T.parent i ∧ right i = T.child i) ∨
    (left i = T.child i ∧ right i = T.parent i)

theorem TreeAt.distinct {N m : ℕ} {T : Tree N m} (h : TreeAt T s) (i : Fin m) :
    h.left i ≠ h.right i := by
  rcases h.orientation i with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
  · exact T.parent_ne_child i
  · exact (T.parent_ne_child i).symm

def ringAt (ds : List (List (Plane.Dart e))) (i : Fin ds.length) : Label ds :=
  ⟨ds.get i,ds.get_mem i⟩

private theorem ringAt_surjective : Function.Surjective (ringAt ds) := by
  rintro ⟨d,mem⟩
  obtain ⟨i,hi,h⟩ := List.mem_iff_getElem.mp mem
  exact ⟨⟨i,hi⟩,Subtype.ext h⟩

private theorem ringAt_injective (obs : ∀ d ∈ ds, G.Obstructing d) (apart : Apart G ds) :
    Function.Injective (ringAt ds) := by
  have nd : ds.Nodup := by
    simpa using (labels_nodup obs apart).map Subtype.val_injective
  intro i j h
  exact Fin.ext (nd.eq_of_getElem_eq i.isLt j.isLt (congrArg Subtype.val h))

private theorem first_mem (positive : ∀ i : Fin ds.length, 0 < (ds.get i).length) (i : Fin ds.length) :
    TreeEdges.firstDart ds positive i ∈ (ringAt ds i).val := List.get_mem _ _

private noncomputable def enclosed (D : Domains n ds)
    (labels : RingComponents.Labels G ds labelsState) (label : Fin (n+1)) : List (Label ds) :=
  ds.attach.filter fun i => decide (∃ z, offRings G ds z ∧ labels.root z = label ∧ z ∈ D.core i)

private theorem enclosed_eq {D : Domains n ds} {cs : List (Part n ds)}
    (dec : Decomposition G ds root D cs) (tri : G.Triangulated)
    (obs : ∀ d ∈ ds, G.Obstructing d) (free : ∀ d ∈ ds, G.Chordless d) (apart : Apart G ds)
    (labels : RingComponents.Labels G ds labelsState) {z : Fin (n+1)} (off : offRings G ds z) :
    enclosed D labels (labels.root z) =
      (ds.attach.filter fun i => decide (z ∈ D.core i)) := by
  apply List.filter_congr
  intro i _
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨x,offX,labelX,core⟩
    have path := (labels.component x z offX off).mp labelX
    exact ((dec.erase_rings_iff_core tri obs free apart offX off).mp path i).mp core
  · intro core
    exact ⟨z,off,rfl,core⟩

private theorem core_inward {D : Domains n ds} {cs : List (Part n ds)}
    (dec : Decomposition G ds root D cs) {i : Label ds} (a : Cut G root i.val)
    {d : Plane.Dart e} (hd : d ∈ i.val) : flank G a.away d ∈ D.core i :=
  (dec.core_iff_cut_open a _).mpr ((a.open_iff _).mpr (a.flank_near hd a.away).1)

private theorem core_outward {D : Domains n ds} {cs : List (Part n ds)}
    (dec : Decomposition G ds root D cs) {i : Label ds} (a : Cut G root i.val)
    {d : Plane.Dart e} (hd : d ∈ i.val) : flank G (a.sides.side root) d ∉ D.core i := by
  intro inside
  have away := ((dec.core_iff_cut_open a _).mp inside).2
  have outward := (a.sides.mem_inside.mp (a.flank_near hd (a.sides.side root)).1).2
  exact (show ∀ b : Bool, b ≠ !b by decide) _ (outward.symm.trans away)

private theorem enclosed_flanks {D : Domains n ds} {cs : List (Part n ds)}
    (dec : Decomposition G ds root D cs) (tri : G.Triangulated)
    (obs : ∀ d ∈ ds, G.Obstructing d) (free : ∀ d ∈ ds, G.Chordless d) (apart : Apart G ds)
    (labels : RingComponents.Labels G ds labelsState) {i : Label ds} (a : Cut G root i.val)
    {d : Plane.Dart e} (hd : d ∈ i.val) :
    (enclosed D labels (labels.root (flank G a.away d))).length =
      (enclosed D labels (labels.root (flank G (a.sides.side root) d))).length+1 := by
  classical
  let x := flank G a.away d
  let y := flank G (a.sides.side root) d
  have offX : offRings G ds x := a.flank_offRings apart hd a.away
  have offY : offRings G ds y := a.flank_offRings apart hd (a.sides.side root)
  have ring : G.tail d ∈ i.val.map G.tail := List.mem_map_of_mem hd
  have ex : G.H (G.tail d) x := (at_edge a.tri a.away (d:=d) rfl rfl).2.2.1
  have ey : G.H (G.tail d) y := (at_edge a.tri (a.sides.side root) (d:=d) rfl rfl).2.2.1
  have other (j : Label ds) (ne : i ≠ j) : x ∈ D.core j ↔ y ∈ D.core j :=
    (dec.core_at_ring_neighbor apart ne ring offX ex).trans (dec.core_at_ring_neighbor apart ne ring offY ey).symm
  let ix := ds.attach.filter fun j => decide (x ∈ D.core j)
  let iy := ds.attach.filter fun j => decide (y ∈ D.core j)
  have memX (j : Label ds) : j ∈ ix ↔ x ∈ D.core j := by simp [ix]
  have memY (j : Label ds) : j ∈ iy ↔ y ∈ D.core j := by simp [iy]
  have no : i ∉ iy := fun h => core_outward dec a hd ((memY i).mp h)
  have nodup := labels_nodup obs apart
  have left : ix.Nodup := nodup.sublist List.filter_sublist
  have right : (i::iy).Nodup := List.nodup_cons.mpr ⟨no,nodup.sublist List.filter_sublist⟩
  have perm := (List.perm_ext_iff_of_nodup left right).mpr (fun j => by
    rw [List.mem_cons,memX,memY]
    by_cases same : j = i
    · subst j
      have live : x ∈ D.core i := core_inward dec a hd
      simp [live]
    · simpa [same] using other j (Ne.symm same))
  have eq : ix.length = iy.length+1 := perm.length_eq
  rw [enclosed_eq dec tri obs free apart labels offX,enclosed_eq dec tri obs free apart labels offY]
  exact eq

private theorem labels_cell {D : Domains n ds} {cs : List (Part n ds)}
    (dec : Decomposition G ds root D cs) (tri : G.Triangulated)
    (obs : ∀ d ∈ ds, G.Obstructing d) (free : ∀ d ∈ ds, G.Chordless d) (apart : Apart G ds)
    (labels : RingComponents.Labels G ds labelsState)
    {x y : Fin (n+1)} {c p : Part n ds} (hc : c ∈ cs) (hp : p ∈ cs)
    (hx : x ∈ c.own) (hy : y ∈ p.own) (offX : offRings G ds x) (offY : offRings G ds y) :
    labels.root x = labels.root y ↔ c = p := by
  rw [labels.component x y offX offY]
  have same := dec.cell_iff_component tri obs free apart hc hx offX (v:=y)
  constructor
  · intro path
    obtain ⟨q,_,_,unique,_⟩ := dec.component_cell tri obs free apart offY
    exact (unique c hc (same.mpr path).1).trans (unique p hp hy).symm
  · rintro rfl
    exact same.mp ⟨hy,offY⟩

private theorem root_in_cell {D : Domains n ds} {cs : List (Part n ds)}
    (dec : Decomposition G ds root D cs) {c : Part n ds} (hc : c ∈ cs)
    (key : c.key = none) : root ∈ c.own := by
  rw [(dec.direct c hc).2,Regions.remainder_mem,key]
  refine ⟨List.mem_finRange _,?_⟩
  intro i _ mem
  exact ((dec.interior i root).mp mem).2 (.stay (dec.off _ i.property))

/-- Labels of the actual off-ring components determine all incidence
information in the geometric decomposition. -/
def Named (G : Rotation n e f) {ds : List (List (Plane.Dart e))}
    (cs : List (Part n ds)) (label : Fin (n+1) → Fin (n+1)) (T : Tree (n+1) ds.length) :=
  ∀ c ∈ cs, ∀ x ∈ c.own, offRings G ds x →
    (label x = T.root ↔ c.key = none) ∧
    ∀ i, (label x = T.child i ↔ c.key = some (ringAt ds i)) ∧
      (label x = T.parent i ↔ ringAt ds i ∈ c.kids)

/-- Orient the stored ring edges at the chosen root. The depth increases
by one on each edge because only that ring changes its side. -/
theorem tree_named {D : Domains n ds} {cs : List (Part n ds)}
    (dec : Decomposition G ds root D cs) (tri : G.Triangulated)
    (obs : ∀ d ∈ ds, G.Obstructing d) (free : ∀ d ∈ ds, G.Chordless d) (apart : Apart G ds)
    (labels : RingComponents.Labels G ds labelsState)
    (positive : ∀ i : Fin ds.length, 0 < (ds.get i).length)
    (data : TreeEdges.Incidences G ds positive labels.root s) :
    ∃ T : Tree (n+1) ds.length, T.root = labels.root root ∧ T.depth T.root = 0 ∧
      (∀ i, T.depth (T.child i) = T.depth (T.parent i)+1) ∧ Named G cs labels.root T ∧ Nonempty (TreeAt T s) := by
  classical
  let cuts (i : Label ds) := make tri (obs _ i.property) (free _ i.property) (dec.off _ i.property)
  let dart := TreeEdges.firstDart ds positive
  let a (i : Fin ds.length) := cuts (ringAt ds i)
  let cv (i : Fin ds.length) := flank G (a i).away (dart i)
  let pv (i : Fin ds.length) := flank G ((a i).sides.side root) (dart i)
  let child := labels.root ∘ cv
  let parent := labels.root ∘ pv
  let depth (r : Fin (n+1)) := (enclosed D labels r).length
  let e (i : Fin ds.length) := Classical.choice (dec.ring_incidence cuts apart (ringAt ds i) (first_mem positive i))
  have offC (i) : offRings G ds (cv i) := (a i).flank_offRings apart (first_mem positive i) _
  have offP (i) : offRings G ds (pv i) := (a i).flank_offRings apart (first_mem positive i) _
  have ownC (i) : cv i ∈ (e i).child.own := (((e i).child_component _).mpr (.stay (offC i))).1
  have ownP (i) : pv i ∈ (e i).parent.own := (((e i).parent_component _).mpr (.stay (offP i))).1
  have exactDepth (i) : depth (child i) = depth (parent i)+1 :=
    enclosed_flanks dec tri obs free apart labels (a i) (first_mem positive i)
  have inject : Function.Injective child := by
    intro i j equal
    have same := (labels_cell dec tri obs free apart labels
      (e i).child_mem (e j).child_mem (ownC i) (ownC j) (offC i) (offC j)).mp equal
    apply ringAt_injective obs apart
    have ki := (e i).child_key
    rw [same,(e j).child_key] at ki
    exact (Option.some.inj ki).symm
  have notRoot (i) : child i ≠ labels.root root := by
    intro equal
    have path := (labels.component _ _ (offC i) dec.off).mp equal
    have side := (a i).component_side path
    have inward := ((a i).sides.mem_inside.mp ((a i).flank_near (first_mem positive i) (a i).away).1).2
    exact (show ∀ b : Bool, b ≠ !b by decide) _ (side.symm.trans inward)
  have live (i) : parent i = labels.root root ∨ ∃ j, child j = parent i := by
    cases key : (e i).parent.key with
    | none =>
      exact .inl ((labels_cell dec tri obs free apart labels
        (e i).parent_mem (e i).parent_mem (ownP i)
        (root_in_cell dec (e i).parent_mem key) (offP i) dec.off).mpr rfl)
    | some p =>
      obtain ⟨j,rfl⟩ := ringAt_surjective p
      have eq := (e j).unique_child _ (e i).parent_mem key
      exact .inr ⟨j,(labels_cell dec tri obs free apart labels
        (e j).child_mem (e i).parent_mem (ownC j) (ownP i) (offC j) (offP i)).mpr eq.symm⟩
  let T : Tree (n+1) ds.length :=
    ⟨labels.root root,parent,child,depth,inject,notRoot,live,fun i => by rw [exactDepth i]; omega⟩
  have rootDepth : depth (labels.root root) = 0 := by
    rw [show depth (labels.root root) = (enclosed D labels (labels.root root)).length from rfl,
      enclosed_eq dec tri obs free apart labels dec.off]
    have out (i : Label ds) : root ∉ D.core i :=
      fun h => ((dec.interior _ _).mp h).2 (.stay (dec.off _ i.property))
    simp [out]
  have named : Named G cs labels.root T := by
    intro c hc x hx off
    have childAt (i) : labels.root x = T.child i ↔ c = (e i).child :=
      labels_cell dec tri obs free apart labels hc (e i).child_mem hx (ownC i) off (offC i)
    have parentAt (i) : labels.root x = T.parent i ↔ c = (e i).parent :=
      labels_cell dec tri obs free apart labels hc (e i).parent_mem hx (ownP i) off (offP i)
    constructor
    · constructor
      · intro eq
        cases key : c.key with
        | none => rfl
        | some p =>
          obtain ⟨i,rfl⟩ := ringAt_surjective p
          have same := (e i).unique_child c hc key
          exact False.elim ((T.root_not_child i) (((childAt i).mpr same).symm.trans eq))
      · intro key
        exact (labels_cell dec tri obs free apart labels hc hc hx
          (root_in_cell dec hc key) off dec.off).mpr rfl
    intro i
    rw [childAt,parentAt]
    exact ⟨⟨fun h => h.symm ▸ (e i).child_key, (e i).unique_child c hc⟩,
      ⟨fun h => h.symm ▸ (e i).parent_kid, (e i).unique_parent c hc⟩⟩
  refine ⟨T,rfl,rootDepth,exactDepth,named,⟨?_⟩⟩
  refine ⟨fun i => labels.root (G.opposite (dart i)),fun i => labels.root (G.opposite (Plane.rev (dart i))),
    data.leftLength,data.rightLength,fun i => ⟨data.left i,data.right i⟩,?_⟩
  intro i
  cases side : (a i).sides.side root
  · right
    simp [T,child,parent,cv,pv,side,Cut.away,flank]
  · left
    simp [T,child,parent,cv,pv,side,Cut.away,flank]

theorem tree_of_decomposition {D : Domains n ds} {cs : List (Part n ds)}
    (dec : Decomposition G ds root D cs) (tri : G.Triangulated)
    (obs : ∀ d ∈ ds, G.Obstructing d) (free : ∀ d ∈ ds, G.Chordless d) (apart : Apart G ds)
    (labels : RingComponents.Labels G ds labelsState)
    (positive : ∀ i : Fin ds.length, 0 < (ds.get i).length)
    (data : TreeEdges.Incidences G ds positive labels.root s) :
    ∃ T : Tree (n+1) ds.length, T.root = labels.root root ∧ T.depth T.root = 0 ∧
      (∀ i, T.depth (T.child i) = T.depth (T.parent i)+1) ∧ Nonempty (TreeAt T s) := by
  obtain ⟨T,root,depth,more,_,memory⟩ := tree_named dec tri obs free apart labels positive data
  exact ⟨T,root,depth,more,memory⟩

/-- The vertex chosen as the physical root can be any unmarked vertex. -/
theorem tree_of_incidences (tri : G.Triangulated)
    (obs : ∀ d ∈ ds, G.Obstructing d) (free : ∀ d ∈ ds, G.Chordless d) (apart : Apart G ds)
    (labels : RingComponents.Labels G ds labelsState)
    (positive : ∀ i : Fin ds.length, 0 < (ds.get i).length)
    (data : TreeEdges.Incidences G ds positive labels.root s) (off : offRings G ds root) :
    ∃ T : Tree (n+1) ds.length, T.root = labels.root root ∧ T.depth T.root = 0 ∧
      (∀ i, T.depth (T.child i) = T.depth (T.parent i)+1) ∧ Nonempty (TreeAt T s) := by
  obtain ⟨D,cs,dec⟩ := decompose_at tri obs free apart off
  exact tree_of_decomposition dec tri obs free apart labels positive data

end DFlat.Ram.Peel
