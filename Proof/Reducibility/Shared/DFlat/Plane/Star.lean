import DFlat.Plane.Reinsert

/-! Non-vacuity test. All three edges are bridges, the central vertex
occurs three times, and there is just one face. -/
namespace DFlat.Plane.Star
open Outside

private instance decAll (P : Dart 3 → Prop) [DecidablePred P] :
    Decidable (∀ a, P a) :=
  decidable_of_iff (∀ i b, P (i,b))
    ⟨fun h a => h a.1 a.2,fun h i b => h (i,b)⟩

private instance decAny (P : Dart 3 → Prop) [DecidablePred P] :
    Decidable (∃ a, P a) :=
  decidable_of_iff (∃ i b, P (i,b))
    ⟨fun ⟨i,b,h⟩ => ⟨(i,b),h⟩,fun ⟨a,h⟩ => ⟨a.1,a.2,h⟩⟩

def tail (a : Dart 3) : Fin 4 := if a.2 then a.1.succ else 0
def step (a : Dart 3) : Dart 3 :=
  if a.2 then (a.1+1,false) else (a.1,true)

private theorem starConnected : Connected (adj tail) (fun _ => True) := by
  have path (a : Fin 4) : Inside (adj tail) (fun _ => True) 0 a := by
    cases a using Fin.cases with
    | zero => exact .stay trivial
    | succ i => exact .edge ⟨(i,false),rfl,rfl⟩ trivial trivial
  exact fun a b _ _ => (path a).rev.trans (path b)

private def advance {α : Type} (f : α → α) (a : α) : Nat → α
  | 0 => a
  | n+1 => f (advance f a n)

private theorem advance_orbit {α : Type} (f : α → α) (a : α) (n : Nat) :
    Orbit f a (advance f a n) := by
  induction n with
  | zero => exact .refl
  | succ _ ih => exact .next ih

private theorem rot : ∀ a b, tail a = tail b →
    ∃ k : Fin 3, advance (fun d => step (rev d)) a k.val = b := by decide +kernel

private theorem faces : ∀ a b : Dart 3, ∃ k : Fin 6, advance step a k.val = b := by
  decide +kernel

def map : Rotation 3 3 0 where
  tail := tail
  face := fun _ => 0
  step := step
  injective := by decide
  surjective := by decide
  follows := by decide
  stays := by intros; rfl
  rotation := by
    intro a b h
    obtain ⟨k,rfl⟩ := rot a b h
    exact advance_orbit _ _ _
  faceCycle := by
    intro a b _
    obtain ⟨k,rfl⟩ := faces a b
    exact advance_orbit _ _ _
  hasFace := by decide
  connected := starConnected

def tour : List (Dart 3) :=
  [(0,false),(0,true),(1,false),(1,true),(2,false),(2,true)]

theorem isFace : map.Face tour := by
  refine ⟨by decide, (0,false), tour.tail, rfl,?_⟩
  simp only [tour,List.tail_cons,List.cons_append,List.nil_append,Rotation.Along]
  repeat first | rfl | constructor

theorem facial : Facial map.H (chain 0 [1,0,2,0,3] 0) :=
  Rotation.facial (G:=map) (by unfold Rotation.Spherical; decide) isFace

theorem extension (c : Fin 4 → Color) (hc : Coloring map.H c) :
    ∃ d, Reaches map.H 5 c d ∧ Coloring map.H d ∧
      Extends Examples.D0000.patch [0,1,0,2,0,3] d :=
  Examples.D0000.onFace map.H 0 [1,0,2,0,3] rfl facial c hc

end DFlat.Plane.Star
