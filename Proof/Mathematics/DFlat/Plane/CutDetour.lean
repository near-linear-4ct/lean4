import DFlat.Plane.CutSideSplit
import DFlat.Plane.Decompose

/-! The faces on one side of a chordless ring join its off-ring
neighbors. Thus detours can avoid the ring without visiting another
ring that is disjoint and non-touching. -/
namespace DFlat.Plane.Rotation
open Outside
variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}
    {s : G.Sides ds} {q : Bool} {u v : Fin (n+1)}

private theorem inside_mono {A B : Fin (n+1) → Prop} (sub : ∀ x, A x → B x)
    (p : Inside G.H A u v) : Inside G.H B u v := by
  induction p with
  | stay h => exact .stay (sub _ h)
  | edge e h k => exact .edge e (sub _ h) (sub _ k)
  | rev _ ih => exact ih.rev
  | trans _ _ left right => exact left.trans right

private theorem bool_side : ∀ a b : Bool, a ≠ !b ↔ a = b := by decide

namespace Sides

def near (s : G.Sides ds) (q : Bool) (v : Fin (n+1)) : Prop :=
  v ∈ s.inside q ∧ ∃ x ∈ ds.map G.tail, G.H x v

variable (t : G.Triangulated) (cy : G.Cycle ds) (free : G.Chordless ds) (ex : s.Exact)
    (occ : s.occupied q)

include t cy free ex occ in
private theorem corner_off {a : Dart e} (on : s.on q a)
    (tail : G.tail a ∈ ds.map G.tail) (head : G.head a ∈ ds.map G.tail) :
    G.off ds (G.opposite a) := by
  intro ring
  have orbit : ∀ d, Orbit G.step a d → d = a ∨ d = G.step a ∨ d = G.step (G.step a) := by
    intro d p
    induction p with
    | refl => exact .inl rfl
    | next _ ih =>
      rcases ih with rfl|rfl|rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
      · exact .inl (t.tri _)
  have onRing (d : Dart e) (same : G.face d = G.face a) : G.tail d ∈ ds.map G.tail := by
    rcases orbit _ (G.faceCycle a d same.symm) with rfl|rfl|rfl
    · exact tail
    · rwa [G.follows]
    · rwa [G.follows]
  have cut (d : Dart e) (same : G.face d = G.face a) :
      s.faceColor (G.face d) ≠ s.faceColor (G.face (rev d)) := by
    apply (ex d).mpr
    have endOn := onRing (G.step d) ((G.stays d).trans same)
    rw [G.follows] at endOn
    exact free d (onRing d same) endOn
  let flag := fun i => decide (i = G.face a)
  have relate (d : Dart e) (left : s.faceColor (G.face d) ≠ !q)
      (right : s.faceColor (G.face (rev d)) ≠ !q) : flag (G.face d) = flag (G.face (rev d)) := by
    have same := ((bool_side _ _).mp left).trans ((bool_side _ _).mp right).symm
    have a1 : G.face d ≠ G.face a := fun h => cut d h same
    have a2 : G.face (rev d) ≠ G.face a := by
      intro h
      exact cut (rev d) h (by simpa only [rev_rev] using same.symm)
    simp [flag,a1,a2]
  obtain ⟨z,out,side,_⟩ := occ
  have degree : 3 ≤ (t.graph.nb z).length := t.localTriangles.minDeg z
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil (l := t.graph.nb z) (by intro nil; simp [nil] at degree)
  obtain ⟨d,hd,_⟩ := (t.adjacency z y).mp hy
  have m : G.off ds (G.tail d) := hd.symm ▸ out
  have col : s.on q d := (s.at_tail d m).symm.trans ((congrArg s.side hd).trans side)
  have eq := Sides.constant ex cy (!q) flag relate ((bool_side _ _).mpr on) ((bool_side _ _).mpr col)
  have different : G.face d ≠ G.face a := fun h => m (onRing d h)
  simp [flag,different] at eq

include cy ex in
private theorem head_color {d : Dart e} (off : G.off ds (G.head d)) :
    s.side (G.head d) = s.faceColor (G.face d) := by
  have eq : s.faceColor (G.face d) = s.faceColor (G.face (rev d)) := by
    apply Classical.byContradiction
    intro ne
    rcases (ex d).mp ne with h|h
    · exact off (cy.head_on h)
    · exact off (List.mem_map_of_mem h)
  exact (s.at_tail (rev d) off).trans eq.symm

private def anchor (r : Rim G ds q) (x : Fin (n+1)) : Fin (n+1) :=
  G.opposite (rev (r.out x))

include t cy free ex occ in
private theorem anchor_data (r : Rim G ds q) {x : Fin (n+1)} (hx : x ∈ ds.map G.tail) :
    anchor r x ∈ s.inside q ∧ G.H x (anchor r x) ∧ G.H (r.move x) (anchor r x) := by
  let d := r.out x
  have out : outer ds q d := r.outer x hx
  have outerEdge := (s.outer_iff ex).mp out
  have on : s.on q (rev d) := (s.mem_id.mp outerEdge.1).resolve_left outerEdge.2
  obtain ⟨a,b⟩ := out.nodes cy
  have tail : G.tail (rev d) ∈ ds.map G.tail := b
  have head : G.head (rev d) ∈ ds.map G.tail := by simpa only [Rotation.head,rev_rev] using a
  have off := corner_off t cy free ex occ on tail head
  have inSide : anchor r x ∈ s.inside q := s.mem_inside.mpr
    ⟨off,(head_color cy ex off).trans ((congrArg s.faceColor (G.stays (rev d))).trans on)⟩
  have adj := Structure.at_edge t true (d:=rev d) rfl rfl
  refine ⟨inSide,?_,adj.2.2.1⟩
  have tx : G.head (rev d) = x := by simpa only [Rotation.head,rev_rev] using r.start x hx
  have ends : G.H (G.head (rev d)) (anchor r x) := adj.2.2.2.1
  rwa [tx] at ends

include t cy free ex occ in
private theorem local_anchor (r : Rim G ds q) {x : Fin (n+1)} (hx : x ∈ ds.map G.tail)
    {a : Dart e} (tail : G.tail a = x) (inSide : G.head a ∈ s.inside q) :
    Inside G.H (fun z => z ∈ s.inside q ∧ G.H x z) (anchor r x) (G.head a) := by
  let A := fun z => z ∈ s.inside q ∧ G.H x z
  let turn := fun a => G.step (rev a)
  have seed : A (anchor r x) := ⟨(anchor_data t cy free ex occ r hx).1,
    (anchor_data t cy free ex occ r hx).2.1⟩
  have reach (d) (walk : Orbit turn (r.out x) d) : G.tail d = x ∧
      (G.head d ∈ s.inside q → Inside G.H A (anchor r x) (G.head d)) := by
    induction walk with
    | refl =>
      exact ⟨r.start x hx,fun h => ((s.mem_inside.mp h).1 ((r.outer x hx).nodes cy).2).elim⟩
    | @next d _ ih =>
      let b := turn d
      have tb : G.tail b = x := by simp [b,turn,G.follows,ih.1]
      refine ⟨tb,?_⟩
      intro next
      change G.head b ∈ s.inside q at next
      change Inside G.H A (anchor r x) (G.head b)
      have dest : A (G.head b) := ⟨next,⟨b,tb,rfl⟩⟩
      have nextData := s.mem_inside.mp next
      have on : s.on q (rev d) := (congrArg s.faceColor (G.stays (rev d))).symm.trans
        ((head_color cy ex nextData.1).symm.trans nextData.2)
      by_cases off : G.off ds (G.head d)
      · have live : G.head d ∈ s.inside q := s.mem_inside.mpr ⟨off,(s.at_tail (rev d) off).trans on⟩
        have prev := ih.2 live
        have sameFace : G.face (rev d) = G.face (G.step b) :=
          ((G.stays b).trans (G.stays (rev d))).symm
        have e : G.head d = G.head b ∨ G.H (G.head d) (G.head b) := by
          have edge := side_triangle t sameFace
          rw [G.follows] at edge
          exact edge
        rcases e with equal|edge
        · rwa [← equal]
        · exact prev.trans (.edge edge ⟨live,⟨d,ih.1,rfl⟩⟩ dest)
      · have onRing : G.head d ∈ ds.map G.tail := Classical.byContradiction off
        have cut := (ex d).mpr (free d (ih.1.symm ▸ hx) onRing)
        have outerD := (s.outer_iff ex).mpr ⟨s.mem_id.mpr (.inr on),
          fun h => cut (h.trans on.symm)⟩
        have same : d = r.out x := (r.first d outerD).symm.trans (congrArg r.out ih.1)
        change Inside G.H A (anchor r x) (G.head (G.step (rev d)))
        rw [same]
        exact .stay seed
  exact (reach a (G.rotation _ _ ((r.start _ hx).trans tail.symm))).2 inSide

include t cy free ex occ in
theorem neighbors_at_connected {x : Fin (n+1)} (hx : x ∈ ds.map G.tail) :
    Connected G.H (fun z => z ∈ s.inside q ∧ G.H x z) := by
  obtain ⟨r⟩ := cy.rim q
  intro u v hu hv
  obtain ⟨a,ha,ea⟩ := hu.2
  obtain ⟨b,hb,eb⟩ := hv.2
  change G.head a = u at ea
  change G.head b = v at eb
  have p := local_anchor t cy free ex occ r hx ha (ea.symm ▸ hu.1)
  have k := local_anchor t cy free ex occ r hx hb (eb.symm ▸ hv.1)
  rw [ea] at p
  rw [eb] at k
  exact p.rev.trans k

include t cy free ex occ in
theorem near_connected : Connected G.H (s.near q) := by
  obtain ⟨r⟩ := cy.rim q
  intro u v hu hv
  obtain ⟨x,hx,exu⟩ := hu.2
  obtain ⟨y,hy,eyv⟩ := hv.2
  have fromRing {z a : Fin (n+1)} (hz : z ∈ ds.map G.tail)
      (ha : a ∈ s.inside q) (e : G.H z a) : Inside G.H (s.near q) (anchor r z) a := by
    obtain ⟨d,tail,head⟩ := e
    change G.head d = a at head
    have p := local_anchor t cy free ex occ r hz tail (head.symm ▸ ha)
    rw [head] at p
    exact inside_mono (fun b h => ⟨h.1,z,hz,h.2⟩) p
  have chain (z) (p : Orbit r.move x z) :
      z ∈ ds.map G.tail ∧ Inside G.H (s.near q) (anchor r x) (anchor r z) := by
    induction p with
    | refl =>
      have h := anchor_data t cy free ex occ r hx
      exact ⟨hx,.stay ⟨h.1,x,hx,h.2.1⟩⟩
    | @next z _ ih =>
      have data := anchor_data t cy free ex occ r ih.1
      have move := ((r.outer z ih.1).nodes cy).2
      exact ⟨move,ih.2.trans (fromRing move data.1 data.2.2).rev⟩
  exact (fromRing hx hu.1 exu).rev.trans
    ((chain y (r.walk cy hx hy)).2.trans (fromRing hy hv.1 eyv))

include t cy free ex occ in
theorem near_nonempty : ∃ z, s.near q z := by
  obtain ⟨r⟩ := cy.rim q
  obtain ⟨d,hd⟩ := cy.nonempty
  have m : G.tail d ∈ ds.map G.tail := List.mem_map_of_mem hd
  have data := anchor_data t cy free ex occ r m
  exact ⟨anchor r (G.tail d),data.1,G.tail d,m,data.2.1⟩

private theorem crosses {a b : Fin (n+1)} (ha : a ∈ s.inside q) (hb : b ∉ s.inside q)
    (edge : G.H a b) : s.near q a := by
  refine ⟨ha,b,?_,reverse_adj edge⟩
  apply Classical.byContradiction
  intro off
  have eq := s.edge a b (s.mem_inside.mp ha).1 off edge
  exact hb (s.mem_inside.mpr ⟨off,eq.symm.trans (s.mem_inside.mp ha).2⟩)

include t cy free ex occ in
/-- A path can be moved into its endpoints' side, keeping every other
vertex restriction that holds on the off-ring neighbors on that side. -/
theorem detour {A : Fin (n+1) → Prop} (keep : ∀ z, s.near q z → A z)
    (hu : u ∈ s.inside q) (hv : v ∈ s.inside q) (path : Inside G.H A u v) :
    Inside G.H (fun z => A z ∧ z ∈ s.inside q) u v := by
  classical
  obtain ⟨a,nearA⟩ := near_nonempty t cy free ex occ
  let D := fun z => A z ∧ z ∈ s.inside q
  let project := fun z => if z ∈ s.inside q then z else a
  have anchorD : D a := ⟨keep _ nearA,nearA.1⟩
  have splice {b c : Fin (n+1)} (p : Inside G.H A b c) :
      Inside G.H D (project b) (project c) := by
    induction p with
    | @stay z ha =>
      by_cases h : z ∈ s.inside q
      · simpa only [project,h,↓reduceIte] using (Inside.stay (H:=G.H) (A:=D) ⟨ha,h⟩)
      · simpa only [project,h,↓reduceIte] using (Inside.stay (H:=G.H) anchorD)
    | @edge b c e ha hc =>
      by_cases m : b ∈ s.inside q <;> by_cases n : c ∈ s.inside q <;> simp only [project,m,n,↓reduceIte]
      · exact .edge e ⟨ha,m⟩ ⟨hc,n⟩
      · exact inside_mono (fun z h => ⟨keep z h,h.1⟩)
          (near_connected t cy free ex occ _ _ (s.crosses m n e) nearA)
      · exact inside_mono (fun z h => ⟨keep z h,h.1⟩)
          (near_connected t cy free ex occ _ _ nearA (s.crosses n m (reverse_adj e)))
      · exact .stay anchorD
    | rev _ ih => exact ih.rev
    | trans _ _ first second => exact first.trans second
  simpa only [project,hu,hv,↓reduceIte,D] using splice path

end Sides

namespace Laminar
open Recurrence.Tree
variable {L : List (List (Dart e))} {root : Fin (n+1)}

def offRings (G : Rotation n e f) (L : List (List (Dart e))) (x : Fin (n+1)) : Prop :=
  ∀ ds ∈ L, G.off ds x

theorem labels_no_edge (pair : Apart G L) {i j : Label L} (ne : i ≠ j)
    {x y : Fin (n+1)} (hx : x ∈ i.val.map G.tail) (hy : y ∈ j.val.map G.tail) :
    ¬ G.H x y := by
  have different : i.val ≠ j.val := fun e => ne (Subtype.ext e)
  obtain ⟨a,ha,ea⟩ := List.mem_iff_getElem.mp i.property
  obtain ⟨b,hb,eb⟩ := List.mem_iff_getElem.mp j.property
  rw [← ea] at hx
  rw [← eb] at hy
  have indices : a ≠ b := fun h => different (ea.symm.trans (h ▸ eb))
  rcases Nat.lt_or_gt_of_ne indices with h|h
  · exact (List.pairwise_iff_getElem.mp pair a b ha hb h x y hx hy).2
  · exact fun e => (List.pairwise_iff_getElem.mp pair b a hb ha h y x hy hx).2 (reverse_adj e)

/-- After deleting all the ring vertices, two remaining vertices are
connected exactly when they have the same side at each ring. -/
theorem erase_rings_iff (cuts : ∀ i : Label L, Cut G root i.val) (apart : Apart G L)
    (hu : offRings G L u) (hv : offRings G L v) :
    Inside G.H (offRings G L) u v ↔ ∀ i : Label L, (cuts i).sides.side u = (cuts i).sides.side v := by
  constructor
  · intro p i
    exact (cuts i).sides.path (inside_mono (fun _ h => h _ i.property) p)
  · induction L with
    | nil =>
      intro _
      exact inside_mono (by simp [offRings]) (G.connected u v trivial trivial)
    | cons ds es ih =>
      intro equal
      let a := cuts ⟨ds,List.mem_cons_self⟩
      let q := a.sides.side u
      have uSide : u ∈ a.sides.inside q := a.sides.mem_inside.mpr ⟨hu _ List.mem_cons_self,rfl⟩
      have vSide : v ∈ a.sides.inside q := a.sides.mem_inside.mpr
        ⟨hv _ List.mem_cons_self,(equal ⟨ds,List.mem_cons_self⟩).symm⟩
      have allOff (z) (h : offRings G es z ∧ z ∈ a.sides.inside q) : offRings G (ds::es) z := by
        intro d p
        rcases List.mem_cons.mp p with rfl|p
        · exact (a.sides.mem_inside.mp h.2).1
        · exact h.1 _ p
      by_cases nil : es = []
      · have keep (z) (hz : z ∈ a.sides.inside q) : offRings G (ds::es) z :=
          allOff z ⟨by simp [nil,offRings],hz⟩
        exact inside_mono keep (Sides.open_connected a.tri a.cycle a.chordless a.exactCut q _ _ uSide vSide)
      have offU : offRings G es u := fun _ h => hu _ (List.mem_cons_of_mem _ h)
      have offV : offRings G es v := fun _ h => hv _ (List.mem_cons_of_mem _ h)
      let rest : ∀ j : Label es, Cut G root j.val := fun j => cuts ⟨j.val,List.mem_cons_of_mem _ j.property⟩
      have cutApart := List.pairwise_cons.mp apart
      have path := ih rest cutApart.2 offU offV (fun i => equal ⟨i.val,List.mem_cons_of_mem _ i.property⟩)
      have keep (z) (h : a.sides.near q z) : offRings G es z := by
        obtain ⟨x,hx,edge⟩ := h.2
        intro d p ring
        exact (cutApart.1 d p x z hx ring).2 edge
      exact inside_mono allOff (Sides.detour a.tri a.cycle a.chordless a.exactCut (a.occupied q)
        keep uSide vSide path)

theorem Decomposition.core_iff_cut_open {D : Domains n L} {cs : List (Part n L)}
    (d : Decomposition G L root D cs) {i : Label L} (a : Cut G root i.val)
    (z : Fin (n+1)) : z ∈ D.core i ↔ a.V z := by
  rw [d.interior]
  change G.off i.val z ∧ ¬Inside G.H (G.off i.val) root z ↔
    G.off i.val z ∧ a.sides.side z = !a.sides.side root
  have flip : ∀ x y : Bool, x ≠ y ↔ y = !x := by decide
  constructor
  · rintro ⟨off,no⟩
    have side := Sides.two_components a.tri a.cycle a.chordless a.exactCut a.root off
    exact ⟨off,(flip _ _).mp (fun same => no (side.mpr same))⟩
  · rintro ⟨off,same⟩
    have side := Sides.two_components a.tri a.cycle a.chordless a.exactCut a.root off
    exact ⟨off,fun p => (flip _ _).mpr same (side.mp p)⟩

/-- The same component test stated using the open interiors in a decomposition. -/
theorem Decomposition.erase_rings_iff_core {D : Domains n L} {cs : List (Part n L)}
    (d : Decomposition G L root D cs) (t : G.Triangulated)
    (obs : ∀ ds ∈ L, G.Obstructing ds) (free : ∀ ds ∈ L, G.Chordless ds) (apart : Apart G L)
    (hu : offRings G L u) (hv : offRings G L v) :
    Inside G.H (offRings G L) u v ↔ ∀ i : Label L, (u ∈ D.core i ↔ v ∈ D.core i) := by
  let cuts : ∀ i : Label L, Cut G root i.val :=
    fun i => make t (obs _ i.property) (free _ i.property) (d.off _ i.property)
  have side (i : Label L) (z : Fin (n+1)) (off : G.off i.val z) :
      z ∈ D.core i ↔ (cuts i).sides.side z = (cuts i).away :=
    (d.core_iff_cut_open (cuts i) z).trans ⟨And.right,fun h => ⟨off,h⟩⟩
  rw [erase_rings_iff cuts apart hu hv]
  constructor <;> intro P i <;> specialize P i
  · rw [side i _ (hu _ i.property),side i _ (hv _ i.property),P]
  · rw [side i _ (hu _ i.property),side i _ (hv _ i.property)] at P
    exact (show ∀ a b r : Bool, (a = r ↔ b = r) → a = b by decide) _ _ _ P

private theorem cell_own {D : Domains n L} {c : Part n L}
    (desc : D.Describes (List.finRange (n+1)) c) (z : Fin (n+1)) :
    z ∈ c.own ↔ (∀ i, c.key = some i → z ∈ D.core i) ∧ ∀ i ∈ c.kids, z ∉ D.core i := by
  rw [desc.2,D.remainder_mem]
  have region : z ∈ D.domain c.key (List.finRange (n+1)) ↔ ∀ i, c.key = some i → z ∈ D.core i := by
    cases c.key <;> simp [Regions.domain]
  rw [region]

private theorem under_child {D : Domains n L} {c : Part n L} (i : Label L)
    (desc : D.Describes (List.finRange (n+1)) c) (under : D.under c.key i) :
    ∃ j ∈ c.kids, i = j ∨ D.below i j := by
  classical
  let l := L.attach.filter fun j => decide (D.under c.key j)
  have mem (j : Label L) : j ∈ l ↔ D.under c.key j := by simp [l]
  obtain ⟨j,hj,last⟩ := D.cover ((mem i).mpr under)
  have max := (mem_outer.mp hj).2
  exact ⟨j,(desc.1 j).mpr ⟨(mem j).mp (mem_outer.mp hj).1,fun k hk => max k ((mem k).mpr hk)⟩,last⟩

private theorem owns_core {D : Domains n L} {c : Part n L} (lam : D.laminar)
    (desc : D.Describes (List.finRange (n+1)) c) {z : Fin (n+1)} (hz : z ∈ c.own) (i : Label L) :
    z ∈ D.core i ↔ ∃ p, c.key = some p ∧ (i = p ∨ D.below p i) := by
  obtain ⟨core,noKids⟩ := (cell_own desc z).mp hz
  have noDesc (under : D.under c.key i) : z ∉ D.core i := by
    obtain ⟨j,hj,same|below⟩ := under_child i desc under
    · exact same.symm ▸ noKids j hj
    · exact fun h => noKids j hj (below (D.core_sub _ h))
  constructor
  · intro hi
    cases key : c.key with
    | none => exact (noDesc (by rw [key]; trivial) hi).elim
    | some p =>
      by_cases same : i = p
      · exact ⟨p,rfl,.inl same⟩
      rcases lam p i (Ne.symm same) with above|below|apart
      · exact ⟨p,rfl,.inr above⟩
      · exact (noDesc (by rw [key]; exact below) hi).elim
      · exact (apart z (D.core_sub p (core p key)) (D.core_sub i hi)).elim
  · rintro ⟨p,h,rfl|above⟩
    · exact core _ h
    · exact above (D.core_sub p (core p h))

private theorem inside_ends {A : Fin (n+1) → Prop} (p : Inside G.H A u v) : A u ∧ A v := by
  induction p with
  | stay h => exact ⟨h,h⟩
  | edge _ h k => exact ⟨h,k⟩
  | rev _ ih => exact ih.symm
  | trans _ _ a b => exact ⟨a.1,b.2⟩

theorem Decomposition.cell_iff_component {D : Domains n L} {cs : List (Part n L)}
    (d : Decomposition G L root D cs) (t : G.Triangulated)
    (obs : ∀ ds ∈ L, G.Obstructing ds) (free : ∀ ds ∈ L, G.Chordless ds) (apart : Apart G L)
    {c : Part n L} (hc : c ∈ cs) (hu : u ∈ c.own) (off : offRings G L u) :
    v ∈ c.own ∧ offRings G L v ↔ Inside G.H (offRings G L) u v := by
  have desc := d.direct c hc
  constructor
  · rintro ⟨hv,offV⟩
    apply (d.erase_rings_iff_core t obs free apart off offV).mpr
    intro i
    exact (owns_core d.nested desc hu i).trans (owns_core d.nested desc hv i).symm
  · intro path
    have offV := (inside_ends path).2
    have eq := (d.erase_rings_iff_core t obs free apart off offV).mp path
    obtain ⟨a,b⟩ := (cell_own desc u).mp hu
    exact ⟨(cell_own desc v).mpr ⟨fun i k => (eq i).mp (a i k),
      fun i hi h => b i hi ((eq i).mpr h)⟩,offV⟩

/-- A nonroot cell has an unmarked vertex adjacent to its parent ring.
The global root is an unmarked vertex of the root cell. -/
theorem Decomposition.cell_representative {D : Domains n L} {cs : List (Part n L)}
    (d : Decomposition G L root D cs) (t : G.Triangulated)
    (obs : ∀ ds ∈ L, G.Obstructing ds) (free : ∀ ds ∈ L, G.Chordless ds) (apart : Apart G L)
    {c : Part n L} (hc : c ∈ cs) :
    ∃ z ∈ c.own, offRings G L z ∧
      (c.key = none → z = root) ∧
      ∀ p, c.key = some p → ∃ x ∈ p.val.map G.tail, G.H x z := by
  have desc := d.direct c hc
  cases key : c.key with
  | none =>
    refine ⟨root,(cell_own desc root).mpr ⟨?_,?_⟩,d.off,fun _ => rfl,?_⟩
    · intro i h
      rw [key] at h
      contradiction
    · intro i _ hi
      exact ((d.interior i root).mp hi).2 (.stay (d.off _ i.property))
    · intro p h
      contradiction
  | some p =>
    let a := make t (obs _ p.property) (free _ p.property) (d.off _ p.property)
    obtain ⟨z,hz,x,hx,edge⟩ :=
      Sides.near_nonempty a.tri a.cycle a.chordless a.exactCut (a.occupied a.away)
    have openSide : a.V z := (a.open_iff z).mpr hz
    have core : z ∈ D.core p := (d.core_iff_cut_open a z).mpr openSide
    have offZ (i : Label L) : G.off i.val z := by
      by_cases h : i = p
      · subst i
        exact openSide.1
      · exact fun ring => labels_no_edge apart (Ne.symm h) hx ring edge
    refine ⟨z,(cell_own desc z).mpr ⟨?_,?_⟩,fun ds mem => offZ ⟨ds,mem⟩,?_ ,?_⟩
    · intro i eq
      rw [key] at eq
      cases eq
      exact core
    · intro i hi on
      have below : D.below i p := by simpa [Regions.under,key] using ((desc.1 i).mp hi).1
      have ne : p ≠ i := fun eq => D.irrefl p (eq.symm ▸ below)
      have far : x ∉ D.core i := by
        intro h
        exact D.separate p x (by rwa [d.boundary]) (below (D.core_sub i h))
      have offX : G.off i.val x := fun mem => labels_disjoint apart ne x hx mem
      have path : Inside G.H (G.off i.val) root x := by
        apply Classical.byContradiction
        intro absent
        exact far ((d.interior i x).mpr ⟨offX,absent⟩)
      exact ((d.interior i z).mp on).2 (path.trans (.edge edge offX (offZ i)))
    · intro eq
      contradiction
    · intro i eq
      cases eq
      exact ⟨x,hx,edge⟩

theorem Decomposition.cell_component {D : Domains n L} {cs : List (Part n L)}
    (d : Decomposition G L root D cs) (t : G.Triangulated)
    (obs : ∀ ds ∈ L, G.Obstructing ds) (free : ∀ ds ∈ L, G.Chordless ds) (apart : Apart G L)
    {c : Part n L} (hc : c ∈ cs) :
    ∃ z ∈ c.own, offRings G L z ∧
      ∀ y, y ∈ c.own ∧ offRings G L y ↔ Inside G.H (offRings G L) z y := by
  obtain ⟨z,hz,off,_,_⟩ := d.cell_representative t obs free apart hc
  exact ⟨z,hz,off,fun _ => d.cell_iff_component t obs free apart hc hz off⟩

end Laminar
end DFlat.Plane.Rotation
