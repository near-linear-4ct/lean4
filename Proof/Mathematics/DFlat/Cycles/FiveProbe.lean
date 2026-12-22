import DFlat.Cycles.FivePattern

/-! An oracle query asks for the component mask at *all* vertices.
The program is executable with any implementation of the oracle. -/

namespace DFlat.Cycles.Five
open Outside

variable {V α : Type} {H : V → V → Prop} {c : V → Color} {x : V} {A B : Color}

abbrev Oracle (V : Type) := (V → Color) → Color → Color → V → V → Bool

def Correct (H : V → V → Prop) (o : Oracle V) :=
  ∀ c A B x y, o c A B x y = true ↔ Joined H c A B x y

theorem oracle_exists (H : V → V → Prop) : ∃ o, Correct H o := by
  classical
  exact ⟨fun c A B x y => decide (Joined H c A B x y),fun _ _ _ _ _ => by simp⟩

def recolor (c : V → Color) (A B : Color) (mask : V → Bool) (x : V) :=
  if mask x then exchange A B (c x) else c x

variable {o : Oracle V}

theorem Correct.flip (ok : Correct H o) (c : V → Color) (A B : Color) (x : V) :
    recolor c A B (o c A B x) = Five.flip H c A B x := by
  funext v
  unfold recolor Five.flip
  split <;> split <;> first | rfl | exact False.elim (by have := ok c A B x v; grind)

inductive Plan (V α : Type) where
  | ret (a : α)
  | probe (c : V → Color) (A B : Color) (x : V) (next : (V → Bool) → Plan V α)

def Plan.eval (o : Oracle V) : Plan V α → α
  | .ret a => a
  | .probe c A B x next => eval o (next (o c A B x))

def Plan.cost (o : Oracle V) : Plan V α → Nat
  | .ret _ => 0
  | .probe c A B x next => cost o (next (o c A B x)) + 1

/-- In the blocked case there are at most four more component searches.
In particular the test on the second color pair also supplies the mask
when we decide to make that change. -/
def resolve (r : Ring V) (c : V → Color) (A B C D : Color)
    (xs : List (V → Color)) : Plan V (List (V → Color)) :=
  .probe c C D r.c fun mask₁ =>
    let t := recolor c C D mask₁
    .probe c B D r.b fun mask₂ =>
      if mask₂ r.d then
        .probe c A C r.a fun mask₃ => .ret (recolor c A C mask₃::t::xs)
      else
        let u := recolor c B D mask₂
        .probe u C D r.e fun mask₃ =>
          if mask₃ r.c then
            .probe u B A r.d fun mask₄ => .ret (recolor u B A mask₄::u::t::xs)
          else .ret (recolor u C D mask₃::u::t::xs)

theorem resolve_cost (r : Ring V) (c : V → Color) (A B C D : Color)
    (xs : List (V → Color)) (o : Oracle V) :
    Plan.cost o (resolve r c A B C D xs) ≤ 4 := by
  simp only [resolve,Plan.cost]
  split
  · simp [Plan.cost]
  · rw [Plan.cost]; split <;> simp [Plan.cost]

end DFlat.Cycles.Five
