import DFlat.Plane.CycleSides
import DFlat.Extension

namespace DFlat.Cycles
open Outside

private def swap (a b x : Color) := if x = a then b else if x = b then a else x

private theorem perm_swap (a b : Color) : Permutes (swap a b) := by
  have t : ∀ x y z, swap x y (swap x y z) = z := by decide
  exact ⟨swap a b,t a b,t a b⟩

/-- A partial bijection of the color names extends to a permutation,
even when the boundary has fewer than four colors. -/
theorem align {ι : Type} (p c : ι → Color) (l : List ι)
    (h : ∀ i ∈ l, ∀ j ∈ l, p i = p j ↔ c i = c j) :
    ∃ f, Permutes f ∧ ∀ i ∈ l, f (c i) = p i := by
  induction l with
  | nil => exact ⟨id,⟨id,fun _ => rfl,fun _ => rfl⟩,by simp⟩
  | cons x xs ih =>
    obtain ⟨f,hf,eq⟩ := ih fun i hi j hj =>
      h i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)
    refine ⟨swap (f (c x)) (p x) ∘ f,(perm_swap _ _).comp hf,?_⟩
    intro i hi
    by_cases b : c i = c x
    · rw [Function.comp_apply,b,← (h i hi x (by simp)).mpr b]
      simp [swap]
    have ne := mt (h i hi x (by simp)).mp b
    have diff : f (c i) ≠ f (c x) := fun q => b (hf.inj q)
    have m := (List.mem_cons.mp hi).resolve_left (fun e => b (congrArg c e))
    rw [Function.comp_apply,swap,ite_eq_right diff,eq i m,ite_eq_right ne]

theorem align_fin {k : Nat} {V : Type} {H : V → V → Prop} (p : Fin k → Color)
    (r : Fin k → V) {c : V → Color} (hc : Coloring H c)
    (pattern : ∀ i j, p i = p j ↔ c (r i) = c (r j)) :
    ∃ f, Permutes f ∧ Coloring H (f ∘ c) ∧ ∀ i, f (c (r i)) = p i := by
  obtain ⟨f,pf,h⟩ := align p (c ∘ r) (List.finRange k) (fun i _ j _ => pattern i j)
  exact ⟨f,pf,fun a b e q => hc a b e (pf.inj q),fun i => h i (List.mem_finRange _)⟩

end DFlat.Cycles

namespace DFlat.Plane.Rotation.Sides
open Outside
variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}

def region (s : G.Sides ds) (q : Bool) (u : Fin (n+1)) :=
  u ∈ ds.map G.tail ∨ s.side u = q

def restrict (s : G.Sides ds) (q : Bool) (u v : Fin (n+1)) :=
  G.H u v ∧ s.region q u ∧ s.region q v

/-- Glue arbitrary compatible side colorings. Only the equalities between
boundary colors must match, and exterior colors are preserved verbatim. -/
theorem glue (s : G.Sides ds) {left right : Fin (n+1) → Color}
    (hl : Coloring (s.restrict true) left) (hr : Coloring (s.restrict false) right)
    (matchColors : ∀ i ∈ ds.map G.tail, ∀ j ∈ ds.map G.tail,
      right i = right j ↔ left i = left j) :
    ∃ full, Coloring G.H full ∧ (∀ v, s.region false v → full v = right v) ∧
      ∃ f, Permutes f ∧ ∀ v, s.region true v → full v = f (left v) := by
  classical
  obtain ⟨f,hf,eq⟩ := Cycles.align right left _ matchColors
  let full := fun v => if s.region false v then right v else f (left v)
  have out (v) (m : s.region false v) : full v = right v := by simp [full,m]
  have inn (v) (m : s.region true v) : full v = f (left v) := by
    by_cases h : s.region false v
    · rw [out _ h]
      exact (eq v (by unfold region at m h; grind)).symm
    · simp [full,h]
  refine ⟨full,?_,out,f,hf,inn⟩
  intro u v edge
  have pair : s.region false u ∧ s.region false v ∨ s.region true u ∧ s.region true v := by
    have h := fun a b => s.edge u v a b edge
    unfold region
    unfold off at h
    grind
  rcases pair with h|h
  · rw [out u h.1,out v h.2]
    exact hr _ _ ⟨edge,h⟩
  · rw [inn u h.1,inn v h.2]
    exact fun e => hl _ _ ⟨edge,h⟩ (hf.inj e)

end DFlat.Plane.Rotation.Sides
