import DFlat.Cycles.Glue

namespace DFlat.Cycles
open Outside

/-- Representation of the local replacements of §13.1. Deleted labels
become isolated, and none is reserved for the new apex. -/
inductive Replacement (V : Type) where
  | chords (fromV : V) (targets : List V)
  | identify (keep drop : V)
  | apex (ns : List V)

namespace Replacement
variable {V : Type} [DecidableEq V] {H : V → V → Prop}

/-- Send original vertices to their new labels. -/
def label : Replacement V → V → Option V
  | .identify a b, x => some (if x = b then a else x)
  | _, x => some x

def added : Replacement V → Option V → Option V → Prop
  | .chords a vs, u, v => ∃ b ∈ vs, u = some a ∧ v = some b
  | .identify _ _, _, _ => False
  | .apex vs, u, v => ∃ b ∈ vs, u = none ∧ v = some b

def graph (r : Replacement V) (H : V → V → Prop) (u v : Option V) : Prop :=
  (∃ a b, H a b ∧ r.label a = u ∧ r.label b = v) ∨ r.added u v ∨ r.added v u

def allows : Replacement V → (V → Color) → Prop
  | .chords a vs, c => ∀ x ∈ vs, c x ≠ c a
  | .identify a b, c => c a = c b
  | .apex vs, c => ∃ k, ∀ x ∈ vs, c x ≠ k

theorem pull (r : Replacement V) {c} (h : Coloring (r.graph H) c) :
    Coloring H (c ∘ r.label) ∧ r.allows (c ∘ r.label) := by
  refine ⟨fun a b e => h _ _ (.inl ⟨a,b,e,rfl,rfl⟩),?_⟩
  cases r with
  | chords a vs =>
    intro x hx
    exact h (some x) (some a) (.inr (.inr ⟨x,hx,rfl,rfl⟩))
  | identify a b => simp [allows,label]
  | apex vs =>
    exact ⟨c none,fun x hx => h (some x) none (.inr (.inr ⟨x,hx,rfl,rfl⟩))⟩

theorem push (r : Replacement V) {c} (hc : Coloring H c) (ok : r.allows c) :
    ∃ d, Coloring (r.graph H) d ∧ d ∘ r.label = c := by
  suffices ∃ d : Option V → Color, d ∘ r.label = c ∧
      ∀ u v, r.added u v → d u ≠ d v by
    obtain ⟨d,eq,extra⟩ := this
    refine ⟨d,?_,eq⟩
    intro u v edge
    rcases edge with ⟨a,b,hab,rfl,rfl⟩|h|h
    · rw [← eq] at hc
      exact hc _ _ hab
    · exact extra u v h
    · exact (extra v u h).symm
  cases r with
  | chords a vs =>
    refine ⟨fun x => x.elim 0 c,rfl,?_⟩
    rintro _ _ ⟨b,hb,rfl,rfl⟩
    exact (ok b hb).symm
  | identify a b =>
    refine ⟨fun x => x.elim 0 c,?_,fun _ _ h => False.elim h⟩
    funext v
    by_cases e : v = b
    · subst v; simpa [label] using (show c a = c b from ok)
    · simp [label,e]
  | apex vs =>
    obtain ⟨k,hk⟩ := ok
    refine ⟨fun x => x.elim k c,rfl,?_⟩
    rintro _ _ ⟨x,hx,rfl,rfl⟩
    exact (hk x hx).symm

theorem spec (r : Replacement V) (c : V → Color) :
    (∃ d, Coloring (r.graph H) d ∧ d ∘ r.label = c) ↔ Coloring H c ∧ r.allows c := by
  constructor
  · rintro ⟨d,hd,rfl⟩; exact r.pull hd
  · exact fun h => r.push h.1 h.2

end Replacement

namespace Four
variable {V : Type}

def replace (x y z w : V) (j : Diagonal) (m : Mode) : Replacement V :=
  match j,m with
  | .first, .equal => .identify x z
  | .first, .different => .chords x [z]
  | .second, .equal => .identify y w
  | .second, .different => .chords y [w]

theorem replace_iff (x y z w : V) (j : Diagonal) (m : Mode) (c : V → Color) :
    (replace x y z w j m).allows c ↔ accepts j m (c x) (c y) (c z) (c w) := by
  cases j <;> cases m <;> simp [replace,Replacement.allows,accepts,ne_comm]

end Four

namespace Five
variable {V : Type}

def replace (r : Ring V) : Mode → Replacement V
  | .single => .chords r.a [r.c,r.d]
  | .equal => .identify r.a r.c
  | .three => .apex r.vertices

theorem apex_iff (r : Ring V) (c : V → Color) :
    (Replacement.apex r.vertices).allows c ↔ Three (c ∘ r.atPos) := by
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k,fun i => h _ ?_⟩
    match i with
    | 0 => change r.a ∈ r.vertices; simp [Ring.vertices]
    | 1 => change r.b ∈ r.vertices; simp [Ring.vertices]
    | 2 => change r.c ∈ r.vertices; simp [Ring.vertices]
    | 3 => change r.d ∈ r.vertices; simp [Ring.vertices]
    | 4 => change r.e ∈ r.vertices; simp [Ring.vertices]
  · rintro ⟨k,h⟩
    refine ⟨k,?_⟩
    intro v hv
    obtain ⟨i,rfl⟩ := Ring.index hv
    exact h i

theorem replace_iff (r : Ring V) (m : Mode) (c : V → Color)
    (hc : Proper (c ∘ r.atPos)) :
    (replace r m).allows c ↔ Matches m (c ∘ r.atPos) := by
  cases m with
  | equal => rfl
  | three => exact apex_iff r c
  | single =>
    change c r.a ≠ c r.b ∧ _ ∧ _ ∧ _ ∧ c r.e ≠ c r.a at hc
    constructor
    · intro h i ne
      match i with
      | 0 => exact False.elim (ne rfl)
      | 1 => exact hc.1.symm
      | 2 => exact h _ (by simp : r.c ∈ [r.c,r.d])
      | 3 => exact h _ (by simp : r.d ∈ [r.c,r.d])
      | 4 => exact hc.2.2.2.2
    · intro h x hx
      simp at hx
      rcases hx with rfl|rfl
      · exact h 2 (by decide)
      · exact h 3 (by decide)

end Five
end DFlat.Cycles
