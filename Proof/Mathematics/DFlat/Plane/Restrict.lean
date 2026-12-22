import DFlat.Plane.RestrictEuler

/-! Restriction of a spherical map to a connected subgraph. First extend
an even mask by zero on deleted edges. Its ambient face labels agree
across every deleted edge. They therefore descend to face labels for
the system of first-return rotations. -/
namespace DFlat.Plane.Rotation
open Outside
variable {n m e f k l : Nat} {G : Rotation n e f} {H : Rotation m k l}
    {v : Fin (m+1) → Fin (n+1)} {keep : Fin e → Prop}

namespace Restriction
variable (r : G.Restriction H v keep)

private def spread (z : Bits k) (xs : List (Fin k)) (i : Fin e) :=
  parity xs (fun j => decide (i=r.edge j) && z j)

private theorem read (z : Bits k) (j : Fin k) :
    r.spread z (List.finRange k) (r.edge j) = z j := by
  have eq : (fun i => decide (r.edge j = r.edge i)) = (fun i => decide (i=j)) := by
    funext i
    exact decide_eq_decide.mpr ⟨fun h => (r.edge_inj j i h).symm,fun h => congrArg r.edge h.symm⟩
  unfold spread
  simp only [congrFun eq,parity_single (List.nodup_finRange k),List.mem_finRange,
    decide_true,Bool.true_and]

private theorem removed (z : Bits k) {i : Fin e} (miss : ¬keep i) :
    r.spread z (List.finRange k) i = false := by
  have ne (j) : i ≠ r.edge j := fun eq => miss ((r.image _).mpr ⟨j,eq.symm⟩)
  simp [spread,ne,parity_zero]

private theorem spread_boundary (z : Bits k) (xs : List (Fin k)) (a : Fin (n+1)) :
    G.boundary (r.spread z xs) a =
      parity xs (fun j => z j && G.incident (r.lift (j,false)) a) := by
  induction xs with
  | nil => simp [spread,boundary,parity_zero]
  | cons i xs ih =>
    have eq : r.spread z (i::xs) =
        fun j => (decide (j=r.edge i) && z i) ^^ r.spread z xs j := rfl
    rw [eq,G.boundary_add,ih,parity_cons]
    cases z i
    · simp [boundary,parity_zero]
    · simp only [Bool.and_true,Bool.true_and]
      exact congrArg (fun t => t ^^ parity xs (fun j => z j && G.incident (r.lift (j,false)) a))
          (G.boundary_single (r.lift (i,false)) a)

private theorem spread_even (z : Bits k) (even : ∀ y, H.boundary z y = false) (x) :
    G.boundary (r.spread z (List.finRange k)) x = false := by
  rw [r.spread_boundary]
  by_cases h : ∃ a, v a = x
  · obtain ⟨y,rfl⟩ := h
    have eq (a) : decide (v a = v y) = decide (a=y) :=
      decide_eq_decide.mpr ⟨r.vertex_inj _ _,congrArg v⟩
    simp only [incident,r.tail,r.head,eq]
    exact even y
  have ne (i) : v i ≠ x := fun e => h ⟨i,e⟩
  simp only [incident,r.tail,r.head,ne,decide_false,Bool.xor_self,Bool.and_false,parity_zero]

theorem spherical (sphere : G.Spherical) (r : G.Restriction H v keep) : H.Spherical := by
  apply H.spherical_of_even
  intro z even
  obtain ⟨y,h⟩ := G.even_is_cut sphere _ (r.spread_even z even)
  let label := fun d => y (G.face d)
  have erase (a : Dart e) (no : ¬keep a.1) : label (G.around a) = label a := by
    have off := (congrFun h a.1).trans (r.removed z no)
    unfold cut at off
    rw [across_rev] at off
    unfold label around
    rw [G.stays]
    exact (show ∀ a b : Bool, (a ^^ b) = false → b = a by decide) _ _ off
  have along (a : Dart k) : label (r.lift (H.step a)) = label (r.lift a) := by
    exact ((r.step a).preserves label erase).trans (congrArg y (G.stays _))
  let w := fun i => label (r.lift (H.hasFace i).choose)
  have constant (a : Dart k) : w (H.face a) = label (r.lift a) := by
    suffices ∀ b, Orbit H.step a b → label (r.lift b) = label (r.lift a) from
      this _ (H.faceCycle a _ (H.hasFace (H.face a)).choose_spec.symm)
    intro b p
    induction p with
    | refl => rfl
    | next _ ih => exact (along _).trans ih
  refine ⟨w,?_⟩
  funext j
  unfold cut across
  simp only [constant]
  exact (congrFun h (r.edge j)).trans (r.read z j)
end Restriction

theorem restrict_edges (G : Rotation n e f) (sphere : G.Spherical)
    (v : Fin (m+1) → Fin (n+1)) (inj : ∀ i j, v i = v j → i = j)
    (keep : Fin e → Prop)
    (ends : ∀ a : Dart e, keep a.1 → ∃ i, v i = G.tail a)
    (nonempty : ∃ i, keep i) (conn : Connected (G.subgraph v keep) (fun _ => True)) :
    ∃ k l, ∃ H : Rotation m k l, H.Spherical ∧ (∀ i j, H.H i j ↔ G.subgraph v keep i j) ∧
      Nonempty (G.Restriction H v keep) := by
  obtain ⟨k,l,H,eq,⟨r⟩⟩ := G.map_exists v inj keep ends nonempty conn
  exact ⟨k,l,H,r.spherical sphere,eq,⟨r⟩⟩

def inducedEdges (G : Rotation n e f) (v : Fin (m+1) → Fin (n+1)) (i : Fin e) :=
  ∀ b, ∃ j, v j = G.tail (i,b)

theorem induced_iff (G : Rotation n e f) (v : Fin (m+1) → Fin (n+1)) (i j) :
    G.subgraph v (G.inducedEdges v) i j ↔ G.H (v i) (v j) := by
  constructor
  · rintro ⟨d,_,a,b⟩
    exact ⟨d,a,b⟩
  rintro ⟨⟨a,k⟩,u,w⟩
  refine ⟨(a,k),?_,u,w⟩
  intro b
  have eq : b=k ∨ b=(!k) := by cases b <;> cases k <;> simp
  rcases eq with rfl|rfl
  · exact ⟨i,u.symm⟩
  exact ⟨j,w.symm⟩

theorem restrict_induced (G : Rotation n e f) (sphere : G.Spherical) (simple : G.Simple)
    (v : Fin (m+1) → Fin (n+1)) (inj : ∀ i j, v i = v j → i = j)
    (edge : ∃ i j, G.H (v i) (v j))
    (conn : Connected (fun i j => G.H (v i) (v j)) (fun _ => True)) :
    ∃ k l, ∃ H : Rotation m k l, H.Simple ∧ H.Spherical ∧
      (∀ i j, H.H i j ↔ G.H (v i) (v j)) ∧ Nonempty (G.Restriction H v (G.inducedEdges v)) := by
  have eq : G.subgraph v (G.inducedEdges v) = fun i j => G.H (v i) (v j) :=
    funext fun i => funext fun j => propext (G.induced_iff v i j)
  obtain ⟨i,j,p⟩ := edge
  obtain ⟨d,mem,_⟩ := (G.induced_iff v i j).mpr p
  obtain ⟨k,l,H,s,good,⟨r⟩⟩ := G.restrict_edges sphere v inj (G.inducedEdges v)
    (fun a ha => ha a.2) ⟨d.1,mem⟩ (by rw [eq];exact conn)
  exact ⟨k,l,H,r.simple simple,s,fun i j => (good i j).trans (G.induced_iff v i j),⟨r⟩⟩

/-- Keep the least edge index joining each unordered pair of distinct
vertices. The two orientations are checked against directed darts, so
the decision does not depend on the choice of signs on parallel edges. -/
def primary (G : Rotation n e f) (i : Fin e) : Prop :=
  ∀ d : Dart e, d.1 = i → G.tail d ≠ G.head d ∧
    ∀ b, G.tail b = G.tail d → G.head b = G.head d → i.val ≤ b.1.val

private theorem least (G : Rotation n e f) (x y : Fin (n+1)) (ne : x ≠ y) (h : G.H x y) :
    ∃ d, G.primary d.1 ∧ G.tail d = x ∧ G.head d = y := by
  obtain ⟨d,dx,dy⟩ := h
  subst x y
  suffices ∀ m, ∀ a : Dart e, a.1.val = m → G.tail a ≠ G.head a →
      ∃ b, G.primary b.1 ∧ G.tail b = G.tail a ∧ G.head b = G.head a from
    this _ d rfl ne
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro a am diff
    by_cases earlier : ∃ c : Dart e, c.1.val < m ∧ G.tail c = G.tail a ∧ G.head c = G.head a
    · obtain ⟨c,lt,p,q⟩ := earlier
      obtain ⟨b,first,u,v⟩ := ih _ lt c rfl (by rwa [p,q])
      exact ⟨b,first,u.trans p,v.trans q⟩
    have bound (c : Dart e) (p : G.tail c = G.tail a) (q : G.head c = G.head a) :
        a.1.val ≤ c.1.val :=
      Nat.le_of_not_lt fun h => earlier ⟨c,by omega,p,q⟩
    refine ⟨a,?_,rfl,rfl⟩
    intro u eq
    have two : u = a ∨ u = rev a := by
      obtain ⟨i,_|_⟩ := u
      all_goals obtain ⟨j,_|_⟩ := a <;> simp [rev] at eq ⊢ <;> exact eq
    rcases two with rfl|rfl
    · exact ⟨diff,bound⟩
    · refine ⟨by simpa only [head,rev_rev] using Ne.symm diff,?_⟩
      intro b p q
      exact bound (rev b) (by simpa only [head,rev_rev] using q)
        (by rw [head,rev_rev];exact p)

theorem primary_adj (G : Rotation n e f) (i j) :
    G.subgraph id G.primary i j ↔ G.H i j ∧ i ≠ j := by
  constructor
  · rintro ⟨d,h,a,b⟩
    change G.tail d = i at a
    change G.head d = j at b
    exact ⟨⟨d,a,b⟩,by rw [← a,← b]; exact (h d rfl).1⟩
  · exact fun ⟨e,ne⟩ => G.least _ _ ne e

theorem primary_connected (G : Rotation n e f) :
    Connected (G.subgraph id G.primary) (fun _ => True) := by
  intro i j _ _
  have p := G.connected i j trivial trivial
  induction p with
  | stay => exact .stay trivial
  | @edge x y e _ _ =>
    by_cases eq : x=y
    · subst x; exact .stay trivial
    exact .edge ((G.primary_adj x y).mpr ⟨e,eq⟩) trivial trivial
  | rev _ ih => exact ih.rev
  | trans _ _ ih jh => exact ih.trans jh

theorem primary_nonempty (G : Rotation n e f) (size : 2 ≤ n+1) :
    ∃ i, G.primary i := by
  apply Classical.byContradiction
  intro empty
  have same (i j) (p : Inside (G.subgraph id G.primary) (fun _ => True) i j) : i=j := by
    induction p with
    | stay => rfl
    | edge edge _ _ =>
      obtain ⟨d,m,_⟩ := edge
      exact (empty ⟨d.1,m⟩).elim
    | rev _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh
  have eq := congrArg Fin.val (same 0 ⟨1,by omega⟩ (G.primary_connected _ _ trivial trivial))
  contradiction

theorem Restriction.primary_simple {H : Rotation n k l} (r : G.Restriction H id G.primary) :
    H.Simple := by
  have ne (a : Dart k) : G.tail (r.lift a) ≠ G.head (r.lift a) :=
    ((r.lift_mem a) _ rfl).1
  constructor
  · intro a h
    exact ne a ((r.tail a).trans (h.trans (r.head a).symm))
  · intro a b ta hb
    have t : G.tail (r.lift a) = G.tail (r.lift b) := (r.tail a).trans (ta.trans (r.tail b).symm)
    have u : G.head (r.lift a) = G.head (r.lift b) := (r.head a).trans (hb.trans (r.head b).symm)
    have eq : (r.lift a).1 = (r.lift b).1 := Fin.ext (Nat.le_antisymm
      (((r.lift_mem a) _ rfl).2 _ t.symm u.symm) (((r.lift_mem b) _ rfl).2 _ t u))
    have pair (x y : Dart e) (h : x.1 = y.1) : x = y ∨ x = rev y := by
      obtain ⟨i,_|_⟩ := x
      all_goals obtain ⟨j,_|_⟩ := y <;> simp [rev] at h ⊢ <;> exact h
    rcases pair _ _ eq with p|p
    · exact r.lift_inj p
    · exact ((ne b) (t.symm.trans (congrArg G.tail p))).elim

/-- Remove loops and keep one representative of each bundle of parallel
edges, preserving the original vertex numbering and the surviving turns. -/
theorem simplify (G : Rotation n e f) (sphere : G.Spherical) (size : 2 ≤ n+1) :
    ∃ k l, ∃ H : Rotation n k l, H.Simple ∧ H.Spherical ∧
      ∀ i j, H.H i j ↔ G.H i j ∧ i ≠ j := by
  obtain ⟨k,l,H,s,adj,⟨r⟩⟩ := G.restrict_edges sphere id (fun _ _ z => z)
    G.primary (fun a _ => ⟨_,rfl⟩) (G.primary_nonempty size) G.primary_connected
  exact ⟨k,l,H,r.primary_simple,s,fun i j => (adj i j).trans (G.primary_adj _ _)⟩

end DFlat.Plane.Rotation
