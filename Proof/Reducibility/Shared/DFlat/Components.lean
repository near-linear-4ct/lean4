import DFlat.Outside

namespace DFlat.Outside
variable {V : Type} {H : V → V → Prop} {c : V → Color}

/-- Paths in a set of vertices. Edges can be traversed in either direction. -/
inductive Inside (H : V → V → Prop) (A : V → Prop) : V → V → Prop
  | stay {x} (hx : A x) : Inside H A x x
  | edge {x y} (e : H x y) (hx : A x) (hy : A y) : Inside H A x y
  | rev {x y} : Inside H A x y → Inside H A y x
  | trans {x y z} : Inside H A x y → Inside H A y z → Inside H A x z

def Connected (H : V → V → Prop) (A : V → Prop) : Prop :=
  ∀ u v, A u → A v → Inside H A u v

/-- Disk separation, stated solely in terms of vertex subsets and the
cyclic order of the heads of boundary edges. Vertices may be repeated. -/
def DiskOrder (H : V → V → Prop) (es : List (V × V)) : Prop :=
  ∀ (A B : V → Prop), Connected H A → Connected H B → (∀ u, A u → B u → False) →
    ∀ (a b c d : V × V), [a,b,c,d].Sublist es →
      A a.2 → B b.2 → A c.2 → B d.2 → False

inductive Same (H : V → V → Prop) (c : V → Color) : V → V → Prop
  | stay {x} : Same H c x x
  | edge {x y} (e : H x y) (eq : delta (c x) (c y) = 1) : Same H c x y
  | rev {x y} : Same H c x y → Same H c y x
  | trans {x y z} : Same H c x y → Same H c y z → Same H c x z

def side (x : Color) : Bool := decide (x.val ≥ 2)
theorem side_eq : ∀ x y, delta x y = 1 → side x = side y := by decide
theorem side_flip : ∀ x y, x ≠ y → delta x y ≠ 1 → side y = !(side x) := by decide

theorem Same.side_eq_of {x y : V} (h : Same H c x y) : side (c x) = side (c y) := by
  induction h with
  | stay => rfl
  | edge _ e => exact side_eq _ _ e
  | rev _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

theorem Same.inside {x y : V} (h : Same H c x y) (a : V) (hx : Same H c a x) :
    Inside H (Same H c a) x y := by
  induction h with
  | stay => exact .stay hx
  | edge e h => exact .edge e hx (hx.trans (.edge e h))
  | rev h ih => exact (ih (hx.trans h.rev)).rev
  | trans h _ ih jh => exact .trans (ih hx) (jh (hx.trans h))

theorem Same.connected (H : V → V → Prop) (c : V → Color) (a : V) :
    Connected H (Same H c a) :=
  fun _ _ x y => (x.rev.trans y).inside a x

/-- Number the components without imposing any BFS algorithm. -/
theorem label_exists {n : Nat} (H : Fin n → Fin n → Prop) (c : Fin n → Color) :
    ∃ tag : Fin n → Nat, ∀ u v, tag u = tag v ↔ Same H c u v := by
  classical
  let Q := {S : Fin n → Prop // ∃ u, S u}
  let representative : Q → Fin n := fun s => Classical.choose s.property
  let comp : Fin n → Q := fun u => ⟨Same H c u, u, .stay⟩
  have rep (u) : Same H c u (representative (comp u)) :=
    Classical.choose_spec (comp u).property
  refine ⟨fun u => (representative (comp u)).val, ?_⟩
  intro u v
  constructor
  · intro e
    have eq : representative (comp u) = representative (comp v) := Fin.ext e
    exact (rep u).trans (by rw [eq]; exact (rep v).rev)
  · intro h
    have e : comp u = comp v := by
      apply Subtype.ext
      funext x
      exact propext ⟨fun g => h.rev.trans g,fun g => h.trans g⟩
    exact congrArg (fun q => (representative q).val) e

end DFlat.Outside
