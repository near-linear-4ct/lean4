import DFlat.Components
import DFlat.Plane.Counting

namespace DFlat.Plane

open Outside

/-- Each edge has exactly two distinct directions, even for a bridge. -/
abbrev Dart (e : Nat) := Fin e × Bool

def rev {e : Nat} (d : Dart e) : Dart e := (d.1,!d.2)
@[simp] theorem rev_rev {e} (d : Dart e) : rev (rev d) = d := by simp [rev]

def adj {n e : Nat} (tail : Dart e → Fin (n+1)) (u v : Fin (n+1)) :=
  ∃ d, tail d = u ∧ tail (rev d) = v

/-- Reflexive, transitive reachability by forward iteration. -/
inductive Orbit {α : Type} (p : α → α) (a : α) : α → Prop
  | refl : Orbit p a a
  | next {b} : Orbit p a b → Orbit p a (p b)

/-- A connected rotation system with n+1 vertices, e edges and f+1 faces.
The extra vertex and face serve as origins for the two parity labelings.
An isolated component of order one needs no nonempty boundary walk. -/
structure Rotation (n e f : Nat) where
  tail : Dart e → Fin (n+1)
  face : Dart e → Fin (f+1)
  step : Dart e → Dart e
  injective : ∀ a b, step a = step b → a = b
  surjective : ∀ a, ∃ b, step b = a
  follows : ∀ a, tail (step a) = tail (rev a)
  stays : ∀ a, face (step a) = face a
  rotation : ∀ a b, tail a = tail b → Orbit (fun x => step (rev x)) a b
  faceCycle : ∀ a b, face a = face b → Orbit step a b
  hasFace : ∀ h, ∃ a, face a = h
  connected : Connected (adj tail) (fun _ => True)

namespace Rotation
variable {n e f : Nat} (G : Rotation n e f)

def Spherical (_ : Rotation n e f) : Prop := (n+1) + (f+1) = e+2

abbrev head (d : Dart e) := G.tail (rev d)
abbrev arc (d : Dart e) := (G.tail d,G.head d)
abbrev H := adj G.tail

theorem side_at_vertex {v : Fin (n+1)} {g : Dart e → Bool}
    (h : ∀ a, G.tail a = v → g a = g (G.step (rev a)))
    {a b : Dart e} (ha : G.tail a = v) (hb : G.tail b = v) : g a = g b := by
  have eq (b : Dart e) (r : Orbit (fun x => G.step (rev x)) a b) :
      G.tail b = v ∧ g a = g b := by
    induction r with
    | refl => exact ⟨ha,rfl⟩
    | @next b _ ih =>
      exact ⟨by simpa only [G.follows,rev_rev] using ih.1,ih.2.trans (h b ih.1)⟩
  exact (eq b (G.rotation a b (ha.trans hb.symm))).2

/-- A label invariant under edge reversal and vertex rotations propagates
along every path in the allowed set A. -/
theorem propagate {A : Fin (n+1) → Prop} {g : Dart e → Bool}
    (edge : ∀ a, A (G.tail a) → g a = g (rev a))
    (around : ∀ a, A (G.tail a) → g a = g (G.step (rev a)))
    {u v : Fin (n+1)} (p : Inside G.H A u v) :
    ∀ a b, G.tail a = u → G.tail b = v → g a = g b := by
  have vertex (u) (h : A u) : ∀ a b, G.tail a = u → G.tail b = u → g a = g b :=
    fun _ _ ha hb => G.side_at_vertex (fun d hd => around d (hd.symm ▸ h)) ha hb
  have path {x y} (q : Inside G.H A x y) :
      ∀ a, G.tail a = x → ∃ b, G.tail b = y ∧ g a = g b := by
    suffices (∀ a, G.tail a = x → ∃ b, G.tail b = y ∧ g a = g b) ∧
        (∀ a, G.tail a = y → ∃ b, G.tail b = x ∧ g a = g b) from this.1
    induction q with
    | stay => exact ⟨fun a ha => ⟨a,ha,rfl⟩,fun a ha => ⟨a,ha,rfl⟩⟩
    | edge he hx hy =>
      obtain ⟨d,hd,hr⟩ := he
      have e := edge d (hd.symm ▸ hx)
      exact ⟨fun a ha => ⟨rev d,hr,(vertex _ hx a d ha hd).trans e⟩,
        fun a ha => ⟨d,hd,(vertex _ hy a _ ha hr).trans e.symm⟩⟩
    | rev _ ih => exact ih.symm
    | trans _ _ ih jh =>
      constructor
      · intro a ha
        obtain ⟨b,hb,ab⟩ := ih.1 a ha
        obtain ⟨c,hc,bc⟩ := jh.1 b hb
        exact ⟨c,hc,ab.trans bc⟩
      · intro a ha
        obtain ⟨b,hb,ab⟩ := jh.2 a ha
        obtain ⟨c,hc,bc⟩ := ih.2 b hb
        exact ⟨c,hc,ab.trans bc⟩
  have ends : A u ∧ A v := by
    induction p with
    | stay h => exact ⟨h,h⟩
    | edge _ h k => exact ⟨h,k⟩
    | rev _ ih => exact ih.symm
    | trans _ _ ih jh => exact ⟨ih.1,jh.2⟩
  intro a b ha hb
  obtain ⟨c,hc,ac⟩ := path p a ha
  exact ac.trans (vertex _ ends.2 c b hc hb)

end Rotation
end DFlat.Plane
