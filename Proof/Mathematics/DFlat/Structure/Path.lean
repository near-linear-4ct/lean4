import DFlat.Structure.Fan

/-!
Every four-edge simple path which follows the exterior boundary continuously
has a non-cut interior vertex with at least two exterior neighbors. For a
continuous traversal, each traversed boundary edge has a triangle on its
ring side. When its third vertex changes at a corner, that corner has a
triangle with two distinct ring vertices (the first step around its fan).
The predicate OuterTrace only asks for these necessary data.
-/
namespace DFlat.Structure
open Trace Outside
variable {g : Patch} {u a b c v x y : Nat}

@[simp] theorem mem_inside : u ∈ insideNeighbors g v ↔ adjacent g v u ∧ Internal g u := by
  simp [insideNeighbors,mem_neighbors,Internal]

@[simp] theorem mem_outside : u ∈ outsideNeighbors g v ↔ adjacent g v u ∧ u < g.ring := by
  simp [outsideNeighbors,mem_neighbors]

def Away (g : Patch) (v w : Nat) := Internal g w ∧ w ≠ v

def NotCut (g : Patch) (v : Nat) := Connected (adjacent g) (Away g v)

def Corner (g : Patch) (v : Nat) : Prop :=
  ∃ x y, x ∈ outsideNeighbors g v ∧ y ∈ outsideNeighbors g v ∧
    x ≠ y ∧ adjacent g x y

def Good (g : Patch) (v : Nat) : Prop :=
  NotCut g v ∧ 2 ≤ (outsideNeighbors g v).length

def OuterTrace (g : Patch) (u a b c v : Nat) : Prop :=
  ∃ x y z t, x < g.ring ∧
    adjacent g x u ∧ adjacent g x a ∧
    adjacent g y a ∧ adjacent g y b ∧
    adjacent g z b ∧ adjacent g z c ∧
    adjacent g t c ∧ adjacent g t v ∧
    (x ≠ y → Corner g a) ∧ (y ≠ z → Corner g b) ∧ (z ≠ t → Corner g c)

theorem links_path {l : List Nat} (h : links g l = true)
    (avoid : ∀ w ∈ l, Away g v w) (hx : x ∈ l) (hy : y ∈ l) :
    Inside (adjacent g) (Away g v) x y := by
  induction l generalizing x y with
  | nil => simp at hx
  | cons a l ih =>
    cases l with
    | nil =>
      simp only [List.mem_singleton] at hx hy
      subst x y
      exact .stay (avoid a (by simp))
    | cons b l =>
      simp only [links,Bool.and_eq_true,List.contains_iff_mem,mem_neighbors] at h
      have ed : Inside (adjacent g) (Away g v) a b :=
        .edge h.1 (avoid a (by simp)) (avoid b (by simp))
      have reach : ∀ w ∈ a::b::l, Inside (adjacent g) (Away g v) a w := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl|p
        · exact .stay (avoid _ hw)
        · exact ed.trans (ih h.2 (fun t ht => avoid t (.tail _ ht)) (.head _) p)
      exact (reach _ hx).rev.trans (reach _ hy)

/-- Stop on the last vertex before the first encounter with v. -/
theorem Within.before {k : Nat} (h : Within g k u v) (ne : u ≠ v) :
    ∃ x, x ∈ insideNeighbors g v ∧ Inside (adjacent g) (Away g v) u x := by
  induction h with
  | stay => exact False.elim (ne rfl)
  | @step a b c k ha ab p ih =>
    by_cases e : b = c
    · subst b
      exact ⟨a,mem_inside.mpr ⟨Or.symm ab,ha⟩,.stay ⟨ha,ne⟩⟩
    obtain ⟨x,m,t⟩ := ih e
    exact ⟨x,m,(Inside.edge ab ⟨ha,ne⟩ ⟨p.first,e⟩).trans t⟩

theorem corner_good (d : BoundedDiameter g 4) (hv : Internal g v)
    {p : List Nat} (fan : localFan g v p = true) (w : Corner g v) : Good g v := by
  obtain ⟨x,y,hx,hy,ne,e⟩ := w
  refine ⟨?_,?_⟩
  · unfold localFan at fan
    split at fan
    · simp only [List.all_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true'] at fan
      have m := List.contains_iff_mem.mpr (mem_neighbors.mpr e)
      have h := (fan x hx y hy).resolve_left ne
      rw [m] at h
      contradiction
    simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,decide_eq_true_eq,
      bne_iff_ne] at fan
    intro a b ha hb
    obtain ⟨r,hr,ar⟩ := (d a v ha.1 hv).before ha.2
    obtain ⟨s,hs,bs⟩ := (d b v hb.1 hv).before hb.2
    exact ar.trans ((links_path fan.2.2 fan.2.1 (fan.1 r hr) (fan.1 s hs)).trans bs.rev)
  · have nodup : [x,y].Nodup := by simp [ne]
    exact nodup.length_le_of_subset (l₂ := outsideNeighbors g v) (by simp [List.cons_subset,hx,hy])

theorem fans_at {i : Nat} {paths : List (List Nat)} (h : fans g i paths = true)
    (l : i ≤ v) (r : v < g.ring + g.inner) : ∃ p, localFan g v p = true := by
  induction paths generalizing i with
  | nil =>
    simp [fans] at h
    omega
  | cons p ps ih =>
    simp only [fans,Bool.and_eq_true] at h
    by_cases e : i = v
    · exact ⟨p,e ▸ h.1⟩
    exact ih h.2 (by omega)

theorem FansVerified.path (f : FansVerified g) (d : BoundedDiameter g 4)
    (hu : Internal g u) (ha : Internal g a) (hb : Internal g b) (hc : Internal g c)
    (hv : Internal g v) (nd : [u,a,b,c,v].Nodup) (bd : OuterTrace g u a b c v) :
    Good g a ∨ Good g b ∨ Good g c := by
  obtain ⟨ps,h⟩ := f
  simp only [checkFans,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  have good : ∀ w, Internal g w → Corner g w → Good g w := by
    intro w hw cw
    obtain ⟨p,f⟩ := fans_at h.2 hw.1 hw.2
    exact corner_good d hw f cw
  obtain ⟨x,y,z,t,hx,xu,xa,_,yb,_,zc,_,tv,i,j,k⟩ := bd
  by_cases e : x ≠ y
  · exact .inl (good a ha (i e))
  have := Classical.byContradiction e
  subst y
  by_cases e : x ≠ z
  · exact .inr (.inl (good b hb (j e)))
  have := Classical.byContradiction e
  subst z
  by_cases e : x ≠ t
  · exact .inr (.inr (good c hc (k e)))
  have := Classical.byContradiction e
  subst t
  have sub : [u,a,b,c,v] ⊆ insideNeighbors g x := by
    simp [List.cons_subset,xu,xa,yb,zc,tv,hu,ha,hb,hc,hv]
  have l := Nat.le_trans (nd.length_le_of_subset sub) (h.1 x hx)
  exact False.elim (by simp at l)

/-- The path criterion of Lemma 3.1(ii), using the relaxed outer trace above. -/
def PathCriterion (g : Patch) : Prop :=
  ∀ u v, Within g 4 u v → ¬ Within g 3 u v →
    ∃ a b c, Internal g a ∧ Internal g b ∧ Internal g c ∧
      adjacent g u a ∧ adjacent g a b ∧ adjacent g b c ∧ adjacent g c v ∧
      [u,a,b,c,v].Nodup ∧
      (OuterTrace g u a b c v → Good g a ∨ Good g b ∨ Good g c)

theorem FansVerified.criterion (f : FansVerified g) (d : BoundedDiameter g 4) :
    PathCriterion g := by
  intro u v p far
  cases p with
  | stay hu => exact False.elim (far (.stay hu))
  | @step _ a _ _ hu ua pa =>
  cases pa with
  | stay ha => exact False.elim (far (.step hu ua (.stay ha)))
  | @step _ b _ _ ha ab pb =>
  cases pb with
  | stay hb => exact False.elim (far (.step hu ua (.step ha ab (.stay hb))))
  | @step _ c _ _ hb bc pc =>
  cases pc with
  | stay hc => exact False.elim (far (.step hu ua (.step ha ab (.step hb bc (.stay hc)))))
  | step hc cv pv =>
  cases pv with
  | stay hv =>
  have nd : [u,a,b,c,v].Nodup := by
    simp [not_or]
    refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_⟩,?_⟩
    · rintro rfl
      exact far (.step hu ab (.step hb bc (.step hc cv (.stay hv))))
    · rintro rfl
      exact far (.step hu bc (.step hc cv (.stay hv)))
    · rintro rfl
      exact far (.step hu cv (.stay hv))
    · rintro rfl
      exact far (.stay hu)
    · rintro rfl
      exact far (.step hu ua (.step ha bc (.step hc cv (.stay hv))))
    · rintro rfl
      exact far (.step hu ua (.step ha cv (.stay hv)))
    · rintro rfl
      exact far (.step hu ua (.stay ha))
    · rintro rfl
      exact far (.step hu ua (.step ha ab (.step hb cv (.stay hv))))
    · rintro rfl
      exact far (.step hu ua (.step ha ab (.stay hb)))
    · rintro rfl
      exact far (.step hu ua (.step ha ab (.step hb bc (.stay hc))))
  exact ⟨a,b,c,ha,hb,hc,ua,ab,bc,cv,nd,f.path d hu ha hb hc hv nd⟩

end DFlat.Structure
