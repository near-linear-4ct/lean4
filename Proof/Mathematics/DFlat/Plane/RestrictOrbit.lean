import DFlat.Plane.CutSideAtlas

/-! First-return maps and finite labels for their orbits. -/
namespace DFlat.Plane
open Classical
namespace Restrict

variable {α : Type} {p : α → α} {x y z : α} {l : List α}

private theorem full_image (nd : l.Nodup) (inj : ∀ x y, p x = p y → x = y)
    (sub : ∀ a ∈ l, p a ∈ l) (h : x ∈ l) : x ∈ l.map p := by
  apply Classical.byContradiction
  intro miss
  have more := List.nodup_cons.mpr ⟨miss,mapped p inj nd⟩
  have le := more.length_le_of_subset (l₂:=l) (by
    intro u m
    rcases List.mem_cons.mp m with rfl|hm
    · exact h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact sub a ha)
  rw [List.length_cons,List.length_map] at le
  omega

theorem inj_of_onto (nd : l.Nodup) (all : ∀ a, a ∈ l)
    (onto : ∀ a, ∃ b, p b = a) : ∀ a b, p a = p b → a = b := by
  let q := fun i => (onto i).choose
  have inv (i) : p (q i) = i := (onto i).choose_spec
  have inj (i j) (eq : q i = q j) : i = j :=
    (inv i).symm.trans ((congrArg p eq).trans (inv j))
  have back (i) : q (p i) = i := by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp (full_image nd inj (fun a _ => all _) (all i))
    rw [inv]
  exact fun i j h => (back i).symm.trans ((congrArg q h).trans (back j))

theorem orbit_symm (nd : l.Nodup) (all : ∀ a, a ∈ l)
    (inj : ∀ a b, p a = p b → a = b) (h : Orbit p x y) : Orbit p y x := by
  have one (b : α) : Orbit p (p b) b := by
    let m := l.filter fun u => decide (Orbit p (p b) u ∨ u = b)
    have mem (u : α) : u ∈ m ↔ Orbit p (p b) u ∨ u = b := by simp [m,all]
    have sub (u : α) (hu : u ∈ m) : p u ∈ m := by
      apply (mem _).mpr
      rcases (mem _).mp hu with a|rfl
      · exact .inl (.next a)
      · exact .inl .refl
    have hb := full_image (nd.sublist List.filter_sublist) inj sub ((mem b).mpr (.inr rfl))
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp hb
    rcases (mem _).mp hu with a|e
    · have t := Orbit.next a
      rw [eq] at t; exact t
    subst u
    rw [eq]
    exact .refl
  induction h with
  | refl => exact .refl
  | next _ ih => exact (one _).follow ih

/-- The last element of a skipped interval is retained. Every earlier
element is absent. In particular the relation does not allow a second
circuit around a vertex before choosing the successor. -/
inductive Seek (p : α → α) (keep : α → Prop) : α → α → Prop
  | found {a} : keep a → Seek p keep a a
  | pass {a b} : ¬keep a → Seek p keep (p a) b → Seek p keep a b

namespace Seek
variable {keep : α → Prop}

theorem kept (h : Seek p keep x y) : keep y := by
  induction h with
  | found a => exact a
  | pass _ _ ih => exact ih

theorem unique (h : Seek p keep x y) (k : Seek p keep x z) : y = z := by
  induction h with
  | found m =>
    cases k with
    | found => rfl
    | pass no => exact (no m).elim
  | pass no _ ih =>
    cases k with
    | found m => exact (no m).elim
    | pass _ k => exact ih k

theorem preserves {β : Type} (h : Seek p keep x y) (f : α → β)
    (step : ∀ a, ¬keep a → f (p a) = f a) : f y = f x := by
  induction h with
  | found => rfl
  | pass no _ ih => exact ih.trans (step _ no)

theorem exists_of_orbit (h : Orbit p x y) (m : keep y) : ∃ z, Seek p keep x z := by
  suffices (∃ z, Seek p keep y z) → ∃ z, Seek p keep x z from this ⟨y,.found m⟩
  clear m
  induction h with
  | refl => exact id
  | @next b _ ih =>
    rintro ⟨z,p⟩
    by_cases k : keep b
    · exact ih ⟨b,.found k⟩
    exact ih ⟨z,.pass k p⟩

/-- An orbit of the ambient permutation projects to an orbit of
first returns, with skipped stretches contracted. -/
theorem project {β : Type} {q : β → β} {lift : β → α}
    (inj : ∀ a b, lift a = lift b → a = b) (live : ∀ a, keep (lift a))
    (onto : ∀ x, keep x → ∃ a, lift a = x)
    (step : ∀ a, Seek p keep (p (lift a)) (lift (q a)))
    {a b} (h : Orbit p (lift a) (lift b)) : Orbit q a b := by
  suffices ∀ z, Orbit p (lift a) z → ∀ t, Seek p keep z (lift t) → Orbit q a t from
    this _ h b (.found (live b))
  intro z path
  induction path with
  | refl =>
    intro t s
    have eq := inj a t ((Seek.found (live a)).unique s)
    subst t; exact .refl
  | @next y _ ih =>
    intro t s
    by_cases m : keep y
    · obtain ⟨u,rfl⟩ := onto _ m
      have e := inj (q u) t ((step u).unique s)
      subst t
      exact .next (ih u (.found m))
    exact ih t (.pass m s)
end Seek

/-- Name each orbit by a representative chosen for the entire orbit
predicate. Equal predicates use exactly the same representative. -/
theorem labels {k : Nat} (pos : 0 < k) (q : Dart k → Dart k)
    (inj : ∀ a b, q a = q b → a = b) :
    ∃ f : Nat, ∃ face : Dart k → Fin (f+1),
      (∀ a, face (q a) = face a) ∧
      (∀ a b, face a = face b → Orbit q a b) ∧
      ∀ i, ∃ a, face a = i := by
  let U := dirs (List.finRange k)
  have nd : U.Nodup := dirs_nodup (List.nodup_finRange _)
  let P := {p : Dart k → Prop // ∃ a, p a}
  let choose := fun p : P => Classical.choose p.property
  let cls := fun a => (⟨Orbit q a,a,.refl⟩ : P)
  let key := fun a => choose (cls a)
  have own (a) : Orbit q a (key a) := Classical.choose_spec (cls a).property
  have equal {a b} (h : Orbit q a b) : key a = key b := by
    have back := orbit_symm nd dirs_mem inj h
    have eq : cls a = cls b := Subtype.ext (funext fun _ => propext
        ⟨fun w => back.follow w,fun w => h.follow w⟩)
    exact congrArg choose eq
  let reps := U.filter fun a => decide (key a = a)
  have mem (a) : key a ∈ reps := List.mem_filter.mpr
    ⟨dirs_mem _,decide_eq_true (equal (own a)).symm⟩
  let x : Dart k := (⟨0,pos⟩,false)
  have hi : 0 < reps.length := List.length_pos_iff.mpr
    (fun e => by have := mem x; rw [e] at this; contradiction)
  let f := reps.length - 1
  let names := Cut.index (l:=reps) (nd.sublist List.filter_sublist)
    (show reps.length = f+1 by unfold f; omega) (by omega)
  refine ⟨f, names.key ∘ key, fun a => congrArg names.key (equal (Orbit.next (.refl (a:=a)))).symm,?_,?_⟩
  · intro a b h
    have eq := congrArg names.read h
    simp only [Function.comp_apply,names.read_key _ (mem _)] at eq
    exact (own a).follow ((show key a = key b from eq).symm ▸ orbit_symm nd dirs_mem inj (own b))
  · intro i
    have h := (List.mem_filter.mp (names.valid i)).2
    exact ⟨names.read i,(congrArg names.key (of_decide_eq_true h)).trans (names.key_read i)⟩

end Restrict
end DFlat.Plane
