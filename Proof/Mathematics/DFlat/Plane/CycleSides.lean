import DFlat.Plane.Circuit
import DFlat.Charge.FromRotation

/-! Orienting a face cut along a simple closed walk. At each vertex
of the walk only two darts can change the face color as one turns
around the vertex. The changes must occur in opposite directions.
Consequently the chosen side stays the same along the entire walk. -/

namespace DFlat.Plane.Rotation
open Outside
variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}
  {a b : Dart e} {u v : Fin (n+1)}

structure Sides (G : Rotation n e f) (ds : List (Dart e)) where
  faceColor : Fin (f+1) → Bool
  side : Fin (n+1) → Bool
  along : ∀ d ∈ ds, faceColor (G.face d) = true
  against : ∀ d ∈ ds, faceColor (G.face (rev d)) = false
  at_tail : ∀ d, G.off ds (G.tail d) → side (G.tail d) = faceColor (G.face d)
  edge : ∀ u v, G.off ds u → G.off ds v → G.H u v → side u = side v
  left : ∀ d ∈ ds, G.off ds (G.opposite d) → side (G.opposite d) = true
  right : ∀ d ∈ ds, G.off ds (G.opposite (rev d)) → side (G.opposite (rev d)) = false

private theorem walk_list (p : G.Walk u ds v) :
    u :: ds.map G.head = ds.map G.tail ++ [v] := by
  induction ds generalizing u with
  | nil => exact congrArg (fun x => [x]) p
  | cons d ds ih =>
    rw [Walk] at p
    rw [List.map_cons,List.map_cons,List.cons_append,p.1]
    exact congrArg (List.cons u) (ih p.2)

theorem Cycle.head_perm (c : G.Cycle ds) : (ds.map G.head).Perm (ds.map G.tail) := by
  obtain ⟨x,h⟩ := c.closed
  exact List.Perm.cons_inv (a := x) (by rw [walk_list h]; exact List.perm_append_comm)

theorem Cycle.head_on (c : G.Cycle ds) (h : a ∈ ds) : G.head a ∈ ds.map G.tail :=
  c.head_perm.mem_iff.mp (List.mem_map_of_mem h)

theorem inj_map {m : Dart e → Fin (n+1)} (p : (ds.map m).Nodup)
    (ha : a ∈ ds) (hb : b ∈ ds) (eq : m a = m b) : a = b := by
  induction ds with
  | nil => contradiction
  | cons d ds ih =>
    rw [List.map_cons,List.nodup_cons] at p
    rcases List.mem_cons.mp ha with rfl|a'
    · rcases List.mem_cons.mp hb with rfl|b'
      · rfl
      · exact False.elim (p.1 (List.mem_map.mpr ⟨_,b',eq.symm⟩))
    rcases List.mem_cons.mp hb with rfl|b'
    · exact False.elim (p.1 (List.mem_map.mpr ⟨_,a',eq⟩))
    exact ih p.2 a' b'

theorem walk_concat {xs ys : List (Dart e)} :
    G.Walk u (xs ++ ys) v ↔ ∃ w, G.Walk u xs w ∧ G.Walk w ys v := by
  induction xs generalizing u with
  | nil => simp [Walk]
  | cons d xs ih =>
    rw [List.cons_append,Walk,ih]
    simp only [Walk]
    constructor
    · rintro ⟨e,w,l,r⟩
      exact ⟨w,⟨e,l⟩,r⟩
    · rintro ⟨w,⟨e,l⟩,r⟩
      exact ⟨e,w,l,r⟩

theorem Cycle.no_reverse (c : G.Cycle ds) (h : a ∈ ds) : rev a ∉ ds := by
  intro p
  obtain ⟨xs,ys,rfl⟩ := List.append_of_mem h
  obtain ⟨u,q⟩ := c.closed
  obtain ⟨w,l,r⟩ := walk_concat.mp q
  have t : G.Walk w (a :: (ys ++ xs)) w := (walk_concat (xs := a::ys) (ys := xs)).mpr ⟨u,r,l⟩
  have perm : (xs ++ a::ys).Perm (a::(ys ++ xs)) := List.perm_append_comm
  have nd := (perm.map G.tail).nodup_iff.mp c.simple
  have len := Nat.le_trans c.length (Nat.le_of_eq perm.length_eq)
  have mem := perm.mem_iff.mp p
  generalize ys ++ xs = zs at t nd len mem
  obtain _|⟨b,_|⟨d,zs⟩⟩ := zs
  · simp at len
  · simp at len
  simp only [Walk] at t
  have eq : b = rev a := inj_map nd (by simp) mem t.2.1
  subst b
  have deq : G.tail d = G.tail a := by simpa only [head,rev_rev] using t.2.2.1
  simp [deq] at nd

theorem walk_boundary (p : G.Walk u ds v) (nd : ds.Nodup) (w : Fin (n+1)) :
    G.boundary (across (mark ds)) w = (decide (u=w) ^^ decide (v=w)) := by
  induction ds generalizing u with
  | nil =>
    change u = v at p
    subst v
    simp [boundary,across,mark,parity_zero]
  | cons d ds ih =>
    rw [Walk] at p
    rw [List.nodup_cons] at nd
    have mark_d (x : Dart e) :
        mark (d::ds) x = (decide (x=d) ^^ mark ds x) := by
      by_cases eq : x = d
      · subst x; simp [mark,nd.1]
      · simp [mark,eq]
    have split : across (mark (d::ds)) =
        fun j => decide (j=d.1) ^^ across (mark ds) j := by
      funext j
      unfold across
      rw [mark_d,mark_d,xor_pair]
      obtain ⟨k,b⟩ := d
      cases b <;> simp
    rw [split,G.boundary_add,G.boundary_single,ih p.2 nd.2,incident,p.1,xor_cancel]

theorem Cycle.cut_labels (c : G.Cycle ds) (sphere : G.Spherical) :
    ∃ L : Bits (f+1), G.cut L = across (mark ds) := by
  obtain ⟨u,p⟩ := c.closed
  have nd : ds.Nodup := by
    have t := List.pairwise_map.mp c.simple
    exact t.imp (fun ne eq => ne (congrArg G.tail eq))
  apply G.even_is_cut sphere
  intro w
  rw [walk_boundary p nd,Bool.xor_self]

variable {L : Bits (f+1)}

private theorem cut_change (eq : G.cut L = across (mark ds)) (d : Dart e) :
    (L (G.face d) ^^ L (G.face (rev d))) = (decide (d ∈ ds) ^^ decide (rev d ∈ ds)) := by
  have t := congrFun eq d.1
  unfold cut at t
  rw [across_rev _ d,across_rev _ d] at t
  exact t

private theorem cut_flip (c : G.Cycle ds) (eq : G.cut L = across (mark ds)) (ha : a ∈ ds) :
    L (G.face (rev a)) ≠ L (G.face a) := by
  have t := cut_change eq a
  rw [decide_eq_true ha,decide_eq_false (c.no_reverse ha)] at t
  intro same
  rw [same,Bool.xor_self] at t
  contradiction

/-- A change across the outgoing cycle edge is undone at the incoming
cycle edge, as they are the only two changes in the local rotation. -/
private theorem consecutive (c : G.Cycle ds) (eq : G.cut L = across (mark ds))
    (ha : a ∈ ds) (hb : b ∈ ds) (join : G.head a = G.tail b) :
    L (G.face a) = L (G.face b) := by
  apply Classical.byContradiction
  intro ne
  let rot := fun d => G.step (rev d)
  have same : L (G.face (rev a)) = L (G.face b) := by
    have t : ∀ x y z : Bool, x ≠ y → y ≠ z → x = z := by decide
    exact t _ _ _ (cut_flip c eq ha) ne
  have orbit : Orbit rot (rot b) b := G.rotation _ _ (by simp [rot,G.follows])
  suffices ∀ d, Orbit rot (rot b) d →
      G.tail d = G.tail b ∧ L (G.face d) ≠ L (G.face b) from (this b orbit).2 rfl
  intro d p
  induction p with
  | refl => exact ⟨by simp [rot,G.follows],by unfold rot; rw [G.stays]; exact cut_flip c eq hb⟩
  | @next d _ ih =>
    obtain ⟨tail,diff⟩ := ih
    have miss : d ∉ ds := fun hd => diff (congrArg (fun x => L (G.face x))
      (inj_map c.simple hd hb tail))
    have back : rev d ∉ ds := by
      intro hd
      have heads : (ds.map G.head).Nodup := c.head_perm.nodup_iff.mpr c.simple
      have t : rev d = a := inj_map heads hd ha (by rw [head,rev_rev,tail,join])
      have r : d = rev a := by rw [← t,rev_rev]
      exact diff ((congrArg (fun x => L (G.face x)) r).trans same)
    have e := cut_change eq d
    rw [decide_eq_false miss,decide_eq_false back,Bool.xor_self] at e
    refine ⟨by simp [rot,G.follows,tail],?_⟩
    unfold rot
    rw [G.stays]
    have t : ∀ x y : Bool, (x ^^ y) = false → x = y := by decide
    rw [← t _ _ e]
    exact diff

theorem Cycle.same_color (c : G.Cycle ds) (eq : G.cut L = across (mark ds))
    (ha : a ∈ ds) (hb : b ∈ ds) : L (G.face a) = L (G.face b) := by
  have path {u v : Fin (n+1)} (xs : List (Dart e)) (p : G.Walk u xs v) (sub : xs ⊆ ds) :
      ∀ r ∈ xs, ∀ s ∈ xs, L (G.face r) = L (G.face s) := by
    induction xs generalizing u with
    | nil => simp
    | cons x xs ih =>
      have eqs : ∀ t ∈ x::xs, L (G.face x) = L (G.face t) := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl|h
        · rfl
        cases xs with
        | nil => contradiction
        | cons y ys =>
          rw [Walk] at p
          have ymem : y ∈ y::ys := .head _
          have join : G.head x = G.tail y := (show G.tail y = G.head x from p.2.1).symm
          exact (consecutive c eq (sub (.head _)) (sub (.tail _ ymem)) join).trans
            (ih p.2 (fun _ m => sub (.tail _ m)) y ymem t h)
      exact fun r hr s hs => (eqs r hr).symm.trans (eqs s hs)
  obtain ⟨x,h⟩ := c.closed
  exact path ds h (List.Subset.refl _) a ha b hb

private theorem off_same (c : G.Cycle ds) (eq : G.cut L = across (mark ds))
    (d : Dart e) (h : G.off ds (G.tail d)) : L (G.face d) = L (G.face (rev d)) := by
  have m : d ∉ ds := fun hd => h (List.mem_map_of_mem hd)
  have r : rev d ∉ ds := by
    intro hd
    apply h
    simpa only [head,rev_rev] using c.head_on hd
  have e := cut_change eq d
  rw [decide_eq_false m,decide_eq_false r,Bool.xor_self] at e
  exact (show ∀ x y : Bool, (x ^^ y) = false → x = y by decide) _ _ e

def Sides.Exact (s : G.Sides ds) :=
  ∀ d, s.faceColor (G.face d) ≠ s.faceColor (G.face (rev d)) ↔ d ∈ ds ∨ rev d ∈ ds

theorem Cycle.sideExact (c : G.Cycle ds) (sphere : G.Spherical) :
    ∃ s : G.Sides ds, s.Exact := by
  classical
  obtain ⟨L,eq⟩ := c.cut_labels sphere
  have start : ∃ d, d ∈ ds := by
    have := c.length
    cases ds with
    | nil => simp at this
    | cons d ds => exact ⟨d,.head _⟩
  obtain ⟨a,ha⟩ := start
  let paint := fun i => decide (L i = L (G.face a))
  let side := fun v => decide (∃ d, G.tail d = v ∧ paint (G.face d) = true)
  have along : ∀ d ∈ ds, paint (G.face d) = true :=
    fun d hd => decide_eq_true (c.same_color eq hd ha)
  have against : ∀ d ∈ ds, paint (G.face (rev d)) = false := by
    intro d hd
    exact decide_eq_false (fun p => cut_flip c eq hd (p.trans (c.same_color eq ha hd)))
  have tail : ∀ d, G.off ds (G.tail d) → side (G.tail d) = paint (G.face d) := by
    intro d h
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro e
      obtain ⟨b,be,t⟩ := of_decide_eq_true e
      have localEq := G.side_at_vertex (v := G.tail d) (g := fun x => L (G.face x))
        (fun x hx => by rw [G.stays]; exact off_same c eq x (hx.symm ▸ h)) be rfl
      unfold paint at t ⊢
      rw [← localEq]
      exact t
    · exact fun t => decide_eq_true ⟨_,rfl,t⟩
  have oppositeColor (d) (h : G.off ds (G.opposite d)) :
      side (G.opposite d) = paint (G.face d) := by
    have revOff : G.off ds (G.tail (rev (G.step d))) := h
    have e := tail _ revOff
    have b := off_same c eq _ revOff
    rw [rev_rev,G.stays] at b
    unfold paint at e ⊢
    rw [b] at e
    exact e
  refine ⟨⟨paint,side,along,against,tail,?_,
    fun d m h => (oppositeColor d h).trans (along d m),
    fun d m h => (oppositeColor _ h).trans (against d m)⟩,?_⟩
  · rintro _ _ hu hv ⟨d,rfl,rfl⟩
    rw [tail _ hu,tail _ hv]
    unfold paint
    rw [off_same c eq d hu]
  · intro d
    change paint (G.face d) ≠ paint (G.face (rev d)) ↔ _
    constructor
    · intro ne
      apply Classical.byContradiction
      intro bad
      have e := cut_change eq d
      rw [decide_eq_false (fun m => bad (.inl m)),decide_eq_false (fun m => bad (.inr m)),
        Bool.xor_self] at e
      have t := (show ∀ x y : Bool, (x ^^ y) = false → x = y by decide) _ _ e
      exact ne (by unfold paint; rw [t])
    · rintro (m|m)
      · rw [along d m,against d m]; decide
      · have x := against _ m
        rw [rev_rev] at x
        rw [x,along _ m]; decide

theorem Cycle.oriented (c : G.Cycle ds) (sphere : G.Spherical) : Nonempty (G.Sides ds) :=
  (c.sideExact sphere).elim (fun s _ => ⟨s⟩)

theorem Cycle.sides (c : G.Cycle ds) (tr : G.Triangulated) : Nonempty (G.Sides ds) :=
  c.oriented tr.sphere

theorem Sides.path (s : G.Sides ds) (p : Inside G.H (G.off ds) u v) :
    s.side u = s.side v := by
  induction p with
  | stay => rfl
  | edge e a b => exact s.edge _ _ a b e
  | rev _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

theorem Cycle.separates (c : G.Cycle ds) (sphere : G.Spherical) (ha : a ∈ ds) (hb : b ∈ ds)
    (x : G.off ds (G.opposite a)) (y : G.off ds (G.opposite (rev b))) :
    ¬ Inside G.H (G.off ds) (G.opposite a) (G.opposite (rev b)) := by
  intro p
  obtain ⟨s⟩ := c.oriented sphere
  have e := s.path p
  rw [s.left _ ha x,s.right _ hb y] at e
  contradiction

end DFlat.Plane.Rotation
