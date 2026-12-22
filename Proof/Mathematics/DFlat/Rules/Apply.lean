import DFlat.Charge.FromRotation

/-!
Order-preserving rule applications in the sense of §4. Labels start at
1. Degree upper bound zero denotes infinity. A zero in a neighbor list
is the exterior gap, corresponding to -1 in the published rule files.
Rows without a gap wrap around. The marked arrow is always 1 → 2.
-/
namespace DFlat.Rules
open Plane

structure Row where
  lo : Nat
  hi : Nat
  ns : List Nat

structure Rule where
  amount : Nat
  rows : List Row

def Rule.row (r : Rule) (i : Nat) : Row :=
  if i = 0 then ⟨0,0,[]⟩ else (r.rows[i-1]?).getD ⟨0,0,[]⟩

def Row.allows (r : Row) (d : Nat) :=
  r.lo ≤ d ∧ (r.hi = 0 ∨ d ≤ r.hi)

def after (j : Nat) : List Nat → Nat
  | x::y::ys => if x = j then y else after j (y::ys)
  | _ => 0

def Rule.spin (r : Rule) (b : Bool) (i j : Nat) :=
  let ns := (r.row i).ns
  let xs := if b then ns.reverse else ns
  after j (xs ++ xs.take 1)

/-- At a degree constrained vertex, a turn is forced in either direction.
The upper bound will not need a global embedding or injectivity. -/
structure Frame (V : Type) where
  degree : V → Nat
  adj : V → V → Prop
  turn : V → V → V → Prop
  next : ∀ {u v x y}, turn u v x → turn u v y → x = y
  prev : ∀ {u v x y}, turn u x v → turn u y v → x = y

variable {V : Type} {G : Frame V} {r : Rule} {u v : V}

def Frame.step (G : Frame V) (b : Bool) (x y z : V) : Prop :=
  if b then G.turn x z y else G.turn x y z

theorem Frame.forced {b : Bool} {x y z w : V}
    (a : G.step b x y z) (c : G.step b x y w) : z = w := by
  cases b
  · exact G.next a c
  · exact G.prev a c

/-- No condition that different labels have different images. -/
structure Match (G : Frame V) (u v : V) (r : Rule) (f : Nat → V) : Prop where
  source : f 1 = u
  target : f 2 = v
  degree : ∀ i, (r.row i).allows (G.degree (f i))
  edge : ∀ i j, j ≠ 0 → j ∈ (r.row i).ns → G.adj (f i) (f j)
  face : ∀ b i j, j ≠ 0 → r.spin b i j ≠ 0 →
    G.step b (f i) (f j) (f (r.spin b i j))

def Applies (G : Frame V) (u v : V) (r : Rule) := ∃ f, Match G u v r f

open Classical in
noncomputable def sent (P : Rule → Prop) (r : Rule) : Nat := if P r then r.amount else 0

def Ruleset := List Rule

noncomputable def transfer (rs : List Rule) (P : Rule → Prop) :=
  (rs.map (sent P)).sum

namespace Rotation
variable {n e f : Nat} {M : Plane.Rotation n e f}

def Turn (M : Plane.Rotation n e f) (x y z : Fin (n+1)) : Prop :=
  ∃ d : Dart e, M.tail d = x ∧ M.head d = y ∧ M.head (M.step (rev d)) = z

theorem Turn.next (h : M.Triangulated) {x y z w : Fin (n+1)}
    (a : Turn M x y z) (b : Turn M x y w) : z = w := by
  obtain ⟨d,hd,ed,rfl⟩ := a
  obtain ⟨p,hp,ep,rfl⟩ := b
  rw [h.unique d p (hd.trans hp.symm) (ed.trans ep.symm)]

theorem Turn.prev (h : M.Triangulated) {x y z w : Fin (n+1)}
    (a : Turn M x z y) (b : Turn M x w y) : z = w := by
  obtain ⟨d,hd,rfl,ed⟩ := a
  obtain ⟨p,hp,rfl,ep⟩ := b
  have eq := M.injective _ _ (h.unique (M.step (rev d)) (M.step (rev p))
    (by simp only [M.follows,rev_rev]; exact hd.trans hp.symm) (ed.trans ep.symm))
  exact congrArg M.tail eq

def frame (h : M.Triangulated) : Frame (Fin (n+1)) where
  degree := h.graph.degree
  adj := M.H
  turn := Turn M
  next := Turn.next h
  prev := Turn.prev h

end Rotation
end DFlat.Rules
