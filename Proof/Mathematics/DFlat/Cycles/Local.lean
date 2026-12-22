import DFlat.Cycles.Chord

/-! A local test for a short chordless obstruction. It suffices to read
the opposite vertices of the immediate incident triangles. -/
namespace DFlat.Plane.Rotation
open Outside
variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}
    {s : G.Sides ds} {a b : Dart e} {q : Bool}

def borders (ds : List (Dart e)) (q : Bool) (d : Dart e) :=
  if q then d ∈ ds else rev d ∈ ds

theorem borders.on (cy : G.Cycle ds) (h : borders ds q a) :
    G.tail a ∈ ds.map G.tail ∧ G.head a ∈ ds.map G.tail := by
  cases q with
  | true => exact ⟨List.mem_map_of_mem h,cy.head_on h⟩
  | false =>
    have m : rev a ∈ ds := h
    exact ⟨by simpa [head] using cy.head_on m,List.mem_map_of_mem m⟩

theorem borders.paint (s : G.Sides ds) (h : borders ds q a) :
    s.faceColor (G.face a) = q ∧ s.faceColor (G.face (rev a)) ≠ q := by
  cases q with
  | true => exact ⟨s.along a h,by rw [s.against a h];decide⟩
  | false =>
    have m : rev a ∈ ds := h
    have p := s.against _ m
    rw [rev_rev] at p
    exact ⟨p,by rw [s.along _ m]; decide⟩

private theorem neighbor_dart (G : Rotation n e f) (x : Fin (n+1)) : ∃ d, G.tail d = x := by
  obtain ⟨a,_⟩ := G.hasFace 0
  have path {u v} (p : Inside G.H (fun _ => True) u v) :
      (∃ b, G.tail b = u) ↔ ∃ b, G.tail b = v := by
    induction p with
    | stay => rfl
    | edge h =>
      obtain ⟨d,h,k⟩ := h
      exact ⟨fun _ => ⟨rev d,k⟩,fun _ => ⟨d,h⟩⟩
    | rev _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh
  exact (path (G.connected _ _ trivial trivial)).mp ⟨a,rfl⟩

private theorem has_border (cy : G.Cycle ds) (q) : ∃ a, borders ds q a := by
  have h := cy.length
  cases ds with
  | nil => simp at h
  | cons a l =>
    cases q
    · exact ⟨rev a,by simp [borders]⟩
    · exact ⟨a,by simp [borders]⟩

private theorem outgoing (cy : G.Cycle ds) {x} (on : x ∈ ds.map G.tail) (q : Bool) :
    ∃ a, borders ds q a ∧ G.tail a = x := by
  cases q with
  | true => exact List.mem_map.mp on
  | false =>
    obtain ⟨a,ha,h⟩ := List.mem_map.mp (cy.head_perm.mem_iff.mpr on)
    exact ⟨rev a,by simpa [borders],h⟩

private theorem incoming (cy : G.Cycle ds) {x} (on : x ∈ ds.map G.tail) (q : Bool) :
    ∃ a, borders ds q a ∧ G.head a = x := by
  cases q with
  | true => exact List.mem_map.mp (cy.head_perm.mem_iff.mpr on)
  | false =>
    obtain ⟨a,ha,h⟩ := List.mem_map.mp on
    exact ⟨rev a,by simpa [borders],by simpa [head]⟩

private theorem three (t : G.Triangulated) (eq : G.face b = G.face a) :
    b = a ∨ b = G.step a ∨ b = G.step (G.step a) := by
  have o := G.faceCycle _ _ eq.symm
  clear eq
  induction o with
  | refl => exact .inl rfl
  | next _ ih =>
    rcases ih with rfl|rfl|rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · exact .inl (t.tri _)

/-- If both endpoints are on the cycle then the edge lies on it.
The incident face on side q has no dual neighbor on the same side
across such an edge. -/
private theorem not_internal (free : G.Chordless ds) (exactSide : s.Exact)
    (ha : G.tail a ∈ ds.map G.tail) (hb : G.head a ∈ ds.map G.tail)
    (l : s.faceColor (G.face a) = q) (r : s.faceColor (G.face (rev a)) = q) : False :=
  (exactSide a).mpr (free a ha hb) (l.trans r.symm)

private theorem closed_cover (cy : G.Cycle ds) (ex : s.Exact)
    (P : Fin (f+1) → Prop) (seed : P (G.face a)) (ha : borders ds q a)
    (adj : ∀ d, s.faceColor (G.face d) = q → s.faceColor (G.face (rev d)) = q →
      P (G.face d) → P (G.face (rev d)))
    (b : Dart e) (hb : s.faceColor (G.face b) = q) : P (G.face b) := by
  classical
  have fixed (d) (u : s.faceColor (G.face d) ≠ !q) (v : s.faceColor (G.face (rev d)) ≠ !q) :
      decide (P (G.face d)) = decide (P (G.face (rev d))) := by
    have eq₁ : s.faceColor (G.face d) = q := by cases q <;> simpa using u
    have eq₂ : s.faceColor (G.face (rev d)) = q := by cases q <;> simpa using v
    exact decide_eq_decide.mpr ⟨adj _ eq₁ eq₂,by simpa only [rev_rev] using adj (rev d) eq₂ (by rw [rev_rev]; exact eq₁)⟩
  have eq := Sides.constant ex cy (!q) (fun i => decide (P i)) fixed
    (i := G.face b) (j := G.face a) (by rw [hb]; simp) (by rw [(ha.paint s).1];simp)
  exact of_decide_eq_true (eq.trans (decide_eq_true seed))

private theorem ends (t : G.Triangulated) (a : Dart e) :
    G.head (G.step (G.step a)) = G.tail a := by
  rw [head,← G.follows,t.tri]

private theorem triangle_empty (t : G.Triangulated) (cy : G.Cycle ds) (ex : s.Exact)
    (free : G.Chordless ds) (ha : borders ds q a)
    (m : G.opposite a ∈ ds.map G.tail)
    {x} (offx : G.off ds x) (hx : s.side x = q) : False := by
  obtain ⟨b,rfl⟩ := neighbor_dart G x
  have one (d) (h : G.face d = G.face a) : G.tail d ∈ ds.map G.tail := by
    rcases three t h with rfl|rfl|rfl
    · exact (ha.on cy).1
    · rw [G.follows]; exact (ha.on cy).2
    · rw [G.follows]; exact m
  apply offx
  apply one
  apply closed_cover cy ex (fun f => f = G.face a) rfl ha _ b ((s.at_tail b offx).symm.trans hx)
  intro d l r eq
  have h : G.head d ∈ ds.map G.tail := by
    have w := one (G.step d) ((G.stays _).trans eq)
    rwa [G.follows] at w
  exact False.elim (not_internal free ex (one _ eq) h l r)

private theorem fan_only (t : G.Triangulated) (cy : G.Cycle ds) (ex : s.Exact)
    {z} (same : ∀ d, borders ds q d → G.opposite d = z)
    {x} (offx : G.off ds x) (hx : s.side x = q) : x = z := by
  obtain ⟨b,rfl⟩ := neighbor_dart G x
  obtain ⟨a,ha⟩ := has_border cy q
  let P := fun f => ∃ d, borders ds q d ∧ f = G.face d
  have lift (d) (l : s.faceColor (G.face d) = q) (r : s.faceColor (G.face (rev d)) = q)
      (p : P (G.face d)) : P (G.face (rev d)) := by
    obtain ⟨u,h,eq⟩ := p
    rcases three t eq with rfl|rfl|rfl
    · exact False.elim ((h.paint s).2 r)
    · obtain ⟨v,hv,hv'⟩ := outgoing cy (h.on cy).2 q
      have e : rev (G.step u) = G.step (G.step v) := by
        apply t.unique
        · rw [G.follows]
          exact (same u h).trans (same v hv).symm
        · rw [ends t,hv',head,rev_rev,G.follows]
      exact ⟨v,hv,by rw [e,G.stays,G.stays]⟩
    · obtain ⟨v,hv,hv'⟩ := incoming cy (h.on cy).1 q
      have e : rev (G.step (G.step u)) = G.step v := by
        apply t.unique
        · rw [G.follows]; exact (ends t _).trans hv'.symm
        · rw [head,rev_rev,G.follows]
          exact (same u h).trans (same v hv).symm
      exact ⟨v,hv,by rw [e,G.stays]⟩
  obtain ⟨d,hd,eq⟩ := closed_cover cy ex P ⟨a,ha,rfl⟩ ha lift b ((s.at_tail b offx).symm.trans hx)
  rcases three t eq with rfl|rfl|rfl
  · exact False.elim (offx (hd.on cy).1)
  · rw [G.follows] at offx
    exact False.elim (offx (hd.on cy).2)
  · rw [G.follows]
    exact same _ hd

def Seen (G : Rotation n e f) (ds : List (Dart e)) (q : Bool) :=
  (∀ d, borders ds q d → G.off ds (G.opposite d)) ∧
  (ds.length = 5 → ∃ a b, borders ds q a ∧ borders ds q b ∧ G.opposite a ≠ G.opposite b)

/-- A bounded local test, using only immediate incident faces. For a
pentagon the opposite vertices must not all coincide. -/
theorem Sides.occupied_iff (t : G.Triangulated) (cy : G.Cycle ds) (ex : s.Exact)
    (free : G.Chordless ds) (q : Bool) : s.occupied q ↔ G.Seen ds q := by
  constructor
  · rintro ⟨x,m,h,extra⟩
    refine ⟨fun _ ha a => triangle_empty t cy ex free ha a m h,?_⟩
    intro len
    obtain ⟨y,n,k,ne⟩ := extra len
    apply Classical.byContradiction
    intro no
    obtain ⟨a,ha⟩ := has_border cy q
    have same (d) (hd : borders ds q d) : G.opposite d = G.opposite a :=
      Classical.byContradiction fun neq => no ⟨d,a,hd,ha,neq⟩
    exact ne ((fan_only t cy ex same n k).trans (fan_only t cy ex same m h).symm)
  · rintro ⟨all,diff⟩
    have label (u) (m : borders ds q u) : s.side (G.opposite u) = q := by
      have offu := all _ m
      cases q with
      | true => exact s.left _ m offu
      | false =>
        have h := s.right (rev u) m
        rw [rev_rev] at h
        exact h offu
    by_cases five : ds.length = 5
    · obtain ⟨a,b,ha,hb,ne⟩ := diff five
      exact ⟨_,all _ ha,label _ ha,fun _ => ⟨_,all _ hb,label _ hb,ne.symm⟩⟩
    · obtain ⟨a,ha⟩ := has_border cy q
      exact ⟨_,all _ ha,label _ ha,fun h => (five h).elim⟩

theorem obstructing_iff (t : G.Triangulated) (cy : G.Cycle ds)
    (free : G.Chordless ds) :
    G.Obstructing ds ↔ ds.length ≤ 5 ∧ ∀ q, G.Seen ds q := by
  constructor
  · rintro ⟨_,len,s,ex,b⟩
    exact ⟨len,fun q => (Sides.occupied_iff t cy ex free _).mp (b q)⟩
  · rintro ⟨len,b⟩
    obtain ⟨s,ex⟩ := cy.sideExact t.sphere
    exact ⟨cy,len,s,ex,fun q => (Sides.occupied_iff t cy ex free _).mpr (b q)⟩

end DFlat.Plane.Rotation
