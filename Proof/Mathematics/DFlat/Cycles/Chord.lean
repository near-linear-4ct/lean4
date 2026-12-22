import DFlat.Structure.Obstruction
import DFlat.Plane.SideOrder

/-! A chord of a separating cycle splits its mod-two boundary into
two shorter boundaries. At least one of the two still separates a pair
of the original off-cycle vertices. This works even with nested cycles. -/
namespace DFlat.Plane.Rotation
variable {n e f : Nat} {G : Rotation n e f} {ds p q : List (Dart e)} {d : Dart e}

private theorem arc_length (t : G.Triangulated) (h : G.Walk (G.tail d) p (G.head d))
    (ne : d ∉ p) : 2 ≤ p.length := by
  cases p with
  | nil => exact False.elim (t.noLoop _ h)
  | cons a l =>
    cases l with
    | nil =>
      have eq := t.unique a d h.1 h.2
      exact False.elim (ne (by simp [eq]))
    | cons => simp

private theorem start_mem {x y} (p : List (Dart e)) (h : G.Walk x p y)
    (le : 2 ≤ p.length) : x ∈ p.map G.tail := by
  cases p with
  | nil => simp at le
  | cons a l => exact List.mem_map.mpr ⟨a,.head _,h.1⟩

structure Split (G : Rotation n e f) (ds : List (Dart e)) (d : Dart e)
    (p q : List (Dart e)) : Prop where
  perm : ds.Perm (p ++ q)
  left : G.Cycle (rev d::p)
  right : G.Cycle (d::q)
  ld : d ∉ ds
  rd : rev d ∉ ds
  src : G.tail d ∈ ds.map G.tail
  dst : G.head d ∈ ds.map G.tail

theorem Cycle.split_chord (t : G.Triangulated) (c : G.Cycle ds) (bad : ¬G.Chordless ds) :
    ∃ d p q, G.Split ds d p q := by
  classical
  obtain ⟨d,h⟩ := Classical.not_forall.mp bad
  obtain ⟨src,h⟩ := Classical.not_imp.mp h
  obtain ⟨dst,abs⟩ := Classical.not_imp.mp h
  obtain ⟨x,m,ex⟩ := List.mem_map.mp src
  obtain ⟨l,r,eq⟩ := List.append_of_mem m
  have perm : ds.Perm ((x::r) ++ l) := by rw [eq]; exact List.perm_append_comm
  obtain ⟨a,w⟩ := c.closed
  rw [eq] at w
  obtain ⟨b,wl,wr⟩ := walk_concat.mp w
  have eb : b = G.tail d := (show G.tail x = b from wr.1).symm.trans ex
  have rot : G.Walk (G.tail d) ((x::r) ++ l) (G.tail d) :=
    eb ▸ (walk_concat.mpr ⟨a,wr,wl⟩ : G.Walk b ((x::r) ++ l) b)
  obtain ⟨z,hz,ez⟩ := List.mem_map.mp ((perm.map G.tail).mem_iff.mp dst)
  obtain ⟨p,q,ep⟩ := List.append_of_mem hz
  rw [ep] at perm rot
  obtain ⟨u,hp,hq⟩ := walk_concat.mp rot
  have eu : u = G.head d := (show G.tail z = u from hq.1).symm.trans ez
  rw [eu] at hp hq
  have lp := arc_length t hp (fun a => abs (.inl (perm.mem_iff.mpr (List.mem_append_left _ a))))
  have hqr : G.Walk (G.tail (rev d)) (z::q) (G.head (rev d)) := by
    rw [show G.head (rev d) = G.tail d by simp [head]]; exact hq
  have lq := arc_length t hqr (fun a => abs (.inr (perm.mem_iff.mpr (List.mem_append_right _ a))))
  have nd := (perm.map G.tail).nodup_iff.mp c.simple
  rw [List.map_append,List.nodup_append] at nd
  have il := start_mem _ hp lp
  have ir := start_mem _ hq lq
  refine ⟨d,p,z::q,perm,⟨by simp; omega,?_,?_⟩,⟨by simp at lq ⊢; omega,?_,?_⟩,
    fun h => abs (.inl h),fun h => abs (.inr h),src,dst⟩
  · exact ⟨G.head d,rfl,by simpa [head] using hp⟩
  · exact List.nodup_cons.mpr ⟨fun h => nd.2.2 _ h _ ir rfl,nd.1⟩
  · exact ⟨G.tail d,rfl,hq⟩
  · exact List.nodup_cons.mpr ⟨fun h => nd.2.2 _ il _ h rfl,nd.2.1⟩

namespace Split
variable (h : G.Split ds d p q)
include h

theorem support :
    ((rev d::p).map G.tail ⊆ ds.map G.tail) ∧ ((d::q).map G.tail ⊆ ds.map G.tail) := by
  have eq := h.perm.map G.tail
  rw [List.map_append] at eq
  constructor
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · exact h.dst
    · exact eq.mem_iff.mpr (List.mem_append_left _ m)
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · exact h.src
    · exact eq.mem_iff.mpr (List.mem_append_right _ m)

theorem shorter : (rev d::p).length < ds.length ∧ (d::q).length < ds.length := by
  have l := h.left.length
  have r := h.right.length
  rw [h.perm.length_eq,List.length_append]
  simp only [List.length_cons] at *
  omega

omit h in
private theorem delta {ds : List (Dart e)} (cy : G.Cycle ds) {s : G.Sides ds}
    (ex : s.Exact) (a : Dart e) :
    (s.faceColor (G.face a) ^^ s.faceColor (G.face (rev a))) =
      (mark ds a ^^ mark ds (rev a)) := by
  unfold mark
  by_cases m : a ∈ ds
  · simp [m,cy.no_reverse m,s.along _ m,s.against _ m]
  by_cases r : rev a ∈ ds
  · have eq := s.against _ r
    rw [rev_rev] at eq
    simp [r,m,s.along _ r,eq]
  have eq : s.faceColor (G.face a) = s.faceColor (G.face (rev a)) := by
    apply Classical.byContradiction
    exact fun n => ((ex a).mp n).elim m r
  simp [m,r,eq]

omit h in
private theorem toggle {p : List (Dart e)} (a b : Dart e) (h : b ∉ p) :
    mark (b::p) a = (decide (a=b) ^^ mark p a) := by
  by_cases m : a=b
  · subst a; simp [mark,h]
  · simp [mark,m]

include h in
private theorem parity (cy : G.Cycle ds) (a : Dart e) :
    (mark ds a ^^ (mark (rev d::p) a ^^ mark (d::q) a)) =
      (decide (a=rev d) ^^ decide (a=d)) := by
  have nd : (p ++ q).Nodup := h.perm.nodup_iff.mp
    ((List.pairwise_map.mp cy.simple).imp fun _ eq => by subst_vars; contradiction)
  have rd : rev d ∉ p := fun m => h.rd (h.perm.mem_iff.mpr (List.mem_append_left _ m))
  have ld : d ∉ q := fun m => h.ld (h.perm.mem_iff.mpr (List.mem_append_right _ m))
  have split : mark ds a = (mark p a ^^ mark q a) := by
    unfold mark
    have e : decide (a ∈ ds) = decide (a ∈ p ++ q) := decide_eq_decide.mpr h.perm.mem_iff
    rw [e]
    by_cases m : a ∈ p
    · have n : a ∉ q := fun n => (List.nodup_append.mp nd).2.2 a m a n rfl
      simp [m,n]
    · simp [m]
  rw [split,toggle _ _ rd,toggle _ _ ld,xor_pair (decide (a=rev d)) (mark p a)]
  exact (show ∀ x y : Bool, (x ^^ (y ^^ x)) = y by decide) _ _

theorem labels (cy : G.Cycle ds) {s : G.Sides ds} {r : G.Sides (rev d::p)}
    {t : G.Sides (d::q)} (ex : s.Exact) (er : r.Exact) (et : t.Exact)
    {x y} (offx : G.off ds x) (offy : G.off ds y)
    (left : r.side x = r.side y) (right : t.side x = t.side y) :
    s.side x = s.side y := by
  let g := fun a => s.faceColor (G.face a) ^^ (r.faceColor (G.face a) ^^ t.faceColor (G.face a))
  have edge (a : Dart e) : g a = g (rev a) := by
    have eq : (g a ^^ g (rev a)) = false := by
      unfold g
      rw [xor_pair, xor_pair (r.faceColor _) (t.faceColor _),
        delta cy ex,delta h.left er,delta h.right et]
      rw [xor_pair (mark (rev d::p) a),xor_pair,h.parity cy,h.parity cy]
      have e1 : rev a = rev d ↔ a = d :=
        ⟨fun e => by simpa using congrArg rev e,congrArg rev⟩
      have e2 : rev a = d ↔ a = rev d :=
        ⟨fun e => by simpa using congrArg rev e,fun e => by rw [e,rev_rev]⟩
      rw [decide_eq_decide.mpr e1,decide_eq_decide.mpr e2,Bool.xor_comm (decide (a=d)),
        Bool.xor_self]
    simpa using eq
  have any (u) : ∃ b, G.tail b = u := by
    obtain ⟨a,_⟩ := G.hasFace 0
    have go {w z} (walk : Outside.Inside G.H (fun _ => True) w z) :
        (∃ b, G.tail b = w) ↔ ∃ b, G.tail b = z := by
      induction walk with
      | stay => rfl
      | edge h =>
        obtain ⟨d,h,k⟩ := h
        exact ⟨fun _ => ⟨rev d,k⟩,fun _ => ⟨d,h⟩⟩
      | rev _ ih => exact ih.symm
      | trans _ _ ih jh => exact ih.trans jh
    exact (go (G.connected _ u trivial trivial)).mp ⟨a,rfl⟩
  obtain ⟨a,rfl⟩ := any x
  obtain ⟨b,rfl⟩ := any y
  have eq := G.propagate (g := g) (A := fun _ => True) (fun a _ => edge a)
    (fun a _ => by unfold g; rw [G.stays]; exact edge a)
    (G.connected _ _ trivial trivial) a b rfl rfl
  have val (a) (ha : G.off ds (G.tail a)) :
      g a = (s.side (G.tail a) ^^ (r.side (G.tail a) ^^ t.side (G.tail a))) := by
    rw [s.at_tail _ ha,r.at_tail _ (fun m => ha (h.support.1 m)),
      t.at_tail _ (fun m => ha (h.support.2 m))]
  rw [val a offx,val b offy,left,right] at eq
  simpa using eq

end Split

private theorem smaller {ls : List (Dart e)} {s : G.Sides ls}
    (cy : G.Cycle ls) (limit : ls.length < 5) (ex : s.Exact)
    {x y} (hx : G.off ls x) (hy : G.off ls y) (diff : s.side x ≠ s.side y) :
    G.Obstructing ls := by
  refine ⟨cy,Nat.le_of_lt limit,s,ex,fun b => ?_⟩
  by_cases eq : s.side x = b
  · exact ⟨x,hx,eq,fun h => False.elim (by omega)⟩
  · have a : s.side y = b := by cases b <;> cases e : s.side x <;> cases t : s.side y <;> simp_all
    exact ⟨y,hy,a,fun h => False.elim (by omega)⟩

theorem Obstructing.shorter (t : G.Triangulated) (o : G.Obstructing ds)
    (bad : ¬G.Chordless ds) : ∃ l, G.Obstructing l ∧ l.length < ds.length ∧
      l.map G.tail ⊆ ds.map G.tail := by
  obtain ⟨cy,le,s,ex,full⟩ := o
  obtain ⟨x,hx,sx,_⟩ := full true
  obtain ⟨y,hy,sy,_⟩ := full false
  obtain ⟨d,p,q,h⟩ := cy.split_chord t bad
  obtain ⟨r,er⟩ := h.left.sideExact t.sphere
  obtain ⟨l,el⟩ := h.right.sideExact t.sphere
  by_cases eq : r.side x = r.side y
  · have diff : l.side x ≠ l.side y := by
      intro e
      have j := h.labels cy ex er el hx hy eq e
      simp [sx,sy] at j
    exact ⟨_,smaller h.right (Nat.lt_of_lt_of_le h.shorter.2 le) el
      (fun m => hx (h.support.2 m)) (fun m => hy (h.support.2 m)) diff,h.shorter.2,h.support.2⟩
  · exact ⟨_,smaller h.left (Nat.lt_of_lt_of_le h.shorter.1 le) er
      (fun m => hx (h.support.1 m)) (fun m => hy (h.support.1 m)) eq,h.shorter.1,h.support.1⟩

/-- The cycle may be shortened using only its own vertices. In
particular, the degree bound and non-touching property are inherited. -/
theorem Obstructing.shorten (t : G.Triangulated) (o : G.Obstructing ds) :
    ∃ l, G.Obstructing l ∧ G.Chordless l ∧ l.map G.tail ⊆ ds.map G.tail := by
  suffices ∀ k, ∀ ps : List (Dart e), ps.length ≤ k → G.Obstructing ps →
      ∃ l, G.Obstructing l ∧ G.Chordless l ∧ l.map G.tail ⊆ ps.map G.tail from
    this _ _ (Nat.le_refl _) o
  intro k
  induction k with
  | zero =>
    intro ps le h
    have := h.1.length
    omega
  | succ k ih =>
    intro ps le h
    by_cases b : G.Chordless ps
    · exact ⟨ps,h,b,List.Subset.refl _⟩
    obtain ⟨q,obs,lt,sub⟩ := h.shorter t b
    obtain ⟨l,hl,free,inc⟩ := ih q (by omega) obs
    exact ⟨l,hl,free,fun _ m => sub (inc m)⟩

end DFlat.Plane.Rotation
