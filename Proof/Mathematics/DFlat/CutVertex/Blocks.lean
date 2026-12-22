import DFlat.CutVertex.Separation

/-! For an actual cut, the two components also give the two blocks of
the original internal graph, in the sense of maximal connected induced
subgraphs with no cut vertex. A bridge qualifies as a block. -/
namespace DFlat.CutVertex
open Trace Structure Outside
variable {g : Patch} {x a b v : Nat}

def Uncut (g : Patch) (A : Nat → Prop) :=
  (∀ i, A i → Internal g i) ∧ Connected (adjacent g) A ∧
    ∀ j, Connected (adjacent g) (fun i => A i ∧ i ≠ j)

def Block (g : Patch) (A : Nat → Prop) :=
  Uncut g A ∧ ∀ B, Uncut g B → (∀ i, A i → B i) → ∀ i, B i → A i

def TwoBlocks (g : Patch) (x : Nat) :=
  ∃ A B : Nat → Prop, A ≠ B ∧ Block g A ∧ Block g B ∧ A x ∧ B x ∧
    (∀ i, Internal g i ↔ A i ∨ B i) ∧ (∀ i, A i ∧ B i ↔ i = x) ∧
    ∀ C, Block g C → C x → C = A ∨ C = B

private def side (g : Patch) (x a i : Nat) : Prop :=
  Internal g i ∧ (i = x ∨ Reach g x a i)

private theorem side_root (cut : Cut g x) (a) : side g x a x :=
  ⟨cut.1,.inl rfl⟩

private theorem side_first (h : Away g x a) : side g x a a := ⟨h.1,.inr (.stay h)⟩

private theorem map_path {P Q : Nat → Prop} {u v} (h : Inside (adjacent g) P u v)
    (f : ∀ i, P i → Q i) : Inside (adjacent g) Q u v := by
  induction h with
  | stay m => exact .stay (f _ m)
  | edge e p q => exact .edge e (f _ p) (f _ q)
  | rev _ ih => exact ih.rev
  | trans _ _ ih jh => exact ih.trans jh

private theorem inside_component {u v} (h : Reach g x u v)
    (p : Reach g x a u) :
    Inside (adjacent g) (fun i => side g x a i ∧ i ≠ x) u v := by
  have lift {i} (hi : Away g x i) (r : Reach g x a i) :
      side g x a i ∧ i ≠ x := ⟨⟨hi.1,.inr r⟩,hi.2⟩
  induction h with
  | stay m => exact .stay (lift m p)
  | edge e m n => exact .edge e (lift m p) (lift n (p.trans (.edge e m n)))
  | rev h ih => exact (ih (p.trans h.rev)).rev
  | trans h _ ih jh => exact (ih p).trans (jh (p.trans h))

/-- Any path to the cut may be stopped at its first visit. An edge from
a vertex in the selected component, unless incident to the cut itself,
never takes us to the other component. -/
private theorem to_cut (cut : Cut g x) {u j : Nat} (ju : u ≠ j) (jx : x ≠ j)
    (hu : side g x a u) (path : Inside (adjacent g) (Away g j) u x) :
    Inside (adjacent g) (fun i => side g x a i ∧ i ≠ j) u x := by
  let A := fun i => side g x a i ∧ i ≠ j
  let bad := fun i => A i ∧ ¬ Inside (adjacent g) A i x
  have root : A x := ⟨side_root cut _,jx⟩
  have other {v} (h : bad v) : v ≠ x := by
    rintro rfl
    exact h.2 (.stay root)
  have keep {v w} (h : bad v) (edge : adjacent g v w) (hw : Away g j w) : bad w := by
    have inside : side g x a w := by
      refine ⟨hw.1,?_⟩
      by_cases e : w=x
      · exact .inl e
      have stay := h.1.1.2.resolve_left (other h)
      exact .inr (stay.trans (.edge edge ⟨h.1.1.1,other h⟩ ⟨hw.1,e⟩))
    have m : A w := ⟨inside,hw.2⟩
    exact ⟨m,fun p => h.2 ((Inside.edge edge h.1 m).trans p)⟩
  have iff {i k} (p : Inside (adjacent g) (Away g j) i k) : bad i ↔ bad k := by
    induction p with
    | stay => exact Iff.rfl
    | edge e i j => exact ⟨fun h => keep h e j,fun h => keep h (Or.symm e) i⟩
    | rev _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh
  apply Classical.byContradiction
  intro no
  exact ((iff path).mp ⟨⟨hu,ju⟩,no⟩).2 (.stay root)

private theorem side_uncut (diam : BoundedDiameter g 4) (unique : ∀ i, Cut g i → i = x)
    (cut : Cut g x) (other : Away g x b) (sep : ¬ Reach g x a b) :
    Uncut g (side g x a) := by
  have after (j) : Connected (adjacent g) (fun i => side g x a i ∧ i ≠ j) := by
    intro u v hu hv
    by_cases h : j=x
    · subst j
      have p := hu.1.2.resolve_left hu.2
      have q := hv.1.2.resolve_left hv.2
      exact inside_component (p.rev.trans q) p
    have orig : Connected (adjacent g) (Away g j) := by
      by_cases inside : Internal g j
      · exact Classical.byContradiction fun no => h (unique j ⟨inside,no⟩)
      · intro i k hi hk
        have path : Internal g i → Internal g k → Inside (adjacent g) (Internal g) i k := by
          intro a b
          have walk := diam _ _ a b
          clear a b hi hk
          generalize 4 = n at walk
          induction walk with
          | stay h => exact .stay h
          | step h e w ih => exact (Inside.edge e h w.first).trans ih
        exact map_path (path hi.1 hk.1) (fun w m => ⟨m,fun e => inside (e ▸ m)⟩)
    have go {w} (hw : side g x a w ∧ w ≠ j) :=
      to_cut cut hw.2 (Ne.symm h) hw.1 (orig _ _ ⟨hw.1.1,hw.2⟩ ⟨cut.1,Ne.symm h⟩)
    exact (go hu).trans (go hv).rev
  refine ⟨fun _ h => h.1,?_,after⟩
  have avoid (i) (hi : side g x a i) : i ≠ b := by
    rintro rfl
    exact sep (hi.2.resolve_left other.2)
  exact fun u v hu hv => map_path (after b _ _ ⟨hu,avoid _ hu⟩ ⟨hv,avoid _ hv⟩) (fun _ m => m.1)

private theorem subset_side {C : Nat → Prop} (h : Uncut g C)
    (ha : C a) (avoid : a ≠ x) : ∀ i, C i → side g x a i := by
  intro i hi
  refine ⟨h.1 i hi,?_⟩
  by_cases e : i=x
  · exact .inl e
  exact .inr (map_path (h.2.2 x _ _ ⟨ha,avoid⟩ ⟨hi,e⟩)
    (fun j m => ⟨h.1 j m.1,m.2⟩))

private theorem maximal (h : Uncut g (side g x a)) (ha : Away g x a) :
    Block g (side g x a) :=
  ⟨h,fun _ k sub => subset_side k (sub _ (side_first ha)) ha.2⟩

private theorem same_block {C B} (c : Block g C) (b : Block g B)
    (incl : ∀ i, C i → B i) : C = B :=
  funext fun i => propext ⟨incl i,c.2 B b.1 incl i⟩

theorem blocks (diam : BoundedDiameter g 4) (h : Z3 g)
    (cut : Cut g x) : TwoBlocks g x := by
  obtain ⟨a,b,ha,hb,sep,cover⟩ := (h.1 x cut).1
  have unique := fun i hi => h.2 i x hi cut
  have A := maximal (side_uncut diam unique cut hb sep) ha
  have B := maximal (side_uncut diam unique cut ha (fun p => sep p.rev)) hb
  refine ⟨_,_,?_,A,B,side_root cut _,side_root cut _,?_,?_,?_⟩
  · intro eq
    have k : side g x a b := eq.symm ▸ side_first hb
    exact sep (k.2.resolve_left hb.2)
  · intro i
    constructor
    · intro h
      by_cases e : i=x
      · exact .inl ⟨h,.inl e⟩
      exact (cover _ ⟨h,e⟩).imp (fun p => ⟨h,.inr p⟩) (fun p => ⟨h,.inr p⟩)
    exact fun e => e.elim (fun k => k.1) (fun k => k.1)
  · intro i
    constructor
    · rintro ⟨iA,iB⟩
      apply Classical.byContradiction
      intro ne
      exact sep ((iA.2.resolve_left ne).trans (iB.2.resolve_left ne).rev)
    · rintro rfl
      exact ⟨side_root cut _,side_root cut _⟩
  · intro C block _
    by_cases sub : ∀ i, C i → side g x a i
    · exact .inl (same_block block A sub)
    obtain ⟨j,hj⟩ := Classical.not_forall.mp sub
    have mc := Classical.byContradiction fun no => hj fun h => False.elim (no h)
    have he : j ≠ x := fun e => hj fun _ => e.symm ▸ side_root cut a
    have jb := (cover _ ⟨block.1.1 _ mc,he⟩).resolve_left fun t =>
      hj fun _ => ⟨block.1.1 _ mc,.inr t⟩
    apply Or.inr
    apply same_block block B
    intro i hi
    have m := subset_side block.1 mc he i hi
    exact ⟨m.1,m.2.imp_right (fun p => jb.trans p)⟩

end DFlat.CutVertex
