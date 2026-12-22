import DFlat.Cartwheel.NineFan

/-! A residual two-ring pattern at a flat hub. Label zero denotes the
center and labels 1 through d its neighbors in order. The remaining
4d slots each take four bits. The first such slot is the low nibble. -/

namespace DFlat.Flat
open Plane Rules.Rotation Cartwheel

structure State where
  word : List Nat
  bits : Nat

namespace State

def offset (s : State) (i : Nat) := 4 * (i - (s.word.length + 1))

def lo (s : State) (i : Nat) :=
  if i = 0 then s.word.length
  else if i ≤ s.word.length then (s.word[i-1]?).getD 0
  else 5 + ((s.bits >>> s.offset i) % 4)

def hi (s : State) (i : Nat) :=
  if i = 0 then s.word.length
  else if i ≤ s.word.length then (s.word[i-1]?).getD 0
  else 5 + ((s.bits >>> (s.offset i + 2)) % 4)

def Matches (s : State) (deg : Nat → Nat) :=
  ∀ i, i ≤ 5 * s.word.length → s.lo i ≤ deg i ∧ deg i ≤ s.hi i

structure Realizes {n e f : Nat} {G : Plane.Rotation n e f} (s : State)
    (t : G.Triangulated) (x : Fin (n+1)) (F : Nat → Fin (n+1)) : Prop where
  root : F 0 = x
  degree : s.word.length = t.graph.degree x
  bounds : s.Matches (t.graph.degree ∘ F)
  spin : ∀ p ∈ Fan.triangles s.word, Turn G (F p.1) (F p.2.1) (F p.2.2)

end State

abbrev Groups := List (List Nat × List Nat)

def expand (g : Groups) : List State :=
  g.flatMap fun p => p.2.map (State.mk p.1)

end DFlat.Flat
