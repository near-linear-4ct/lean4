import DFlat.Plane.Rotation

/-! Reflect the surface without relabeling any vertex or directed edge.
The face on one side now occupies the other side of the same edge. -/
namespace DFlat.Plane.Rotation
variable {n e f : Nat} (G : Rotation n e f)

noncomputable def prev (a : Dart e) := Classical.choose (G.surjective a)

@[simp] theorem step_prev (a : Dart e) : G.step (G.prev a) = a :=
  Classical.choose_spec (G.surjective a)

@[simp] theorem prev_step (a : Dart e) : G.prev (G.step a) = a :=
  G.injective _ _ (G.step_prev _)

private theorem backward {α : Type} {p q : α → α} {a b : α}
    (inv : ∀ x, q (p x) = x) (h : Orbit p a b) : Orbit q b a := by
  suffices ∀ x, Orbit q x b → Orbit q x a from this b .refl
  induction h with
  | refl => exact fun _ r => r
  | @next y _ ih =>
    intro x hx
    exact ih x (by simpa only [inv] using Orbit.next hx)

noncomputable def mirror : Rotation n e f where
  tail := G.tail
  face a := G.face (rev a)
  step a := rev (G.prev (rev a))
  injective a b h := by simpa using congrArg (fun d => rev (G.step (rev d))) h
  surjective a := ⟨rev (G.step (rev a)),by simp⟩
  follows a := by simpa using (G.follows (G.prev (rev a))).symm
  stays a := by simpa using (G.stays (G.prev (rev a))).symm
  rotation a b h := backward (p := fun d => G.step (rev d)) (by intro d; simp)
    (G.rotation b a h.symm)
  faceCycle a b h := by
    have path := backward (q:=G.prev) G.prev_step (G.faceCycle (rev b) (rev a) h.symm)
    suffices ∀ d, Orbit G.prev (rev a) d →
        Orbit (fun u => rev (G.prev (rev u))) a (rev d) by simpa using this _ path
    intro d r
    induction r with
    | refl => simp; exact .refl
    | next _ ih => simpa using Orbit.next ih
  hasFace i := by
    obtain ⟨a,h⟩ := G.hasFace i
    exact ⟨rev a,by simpa⟩
  connected := G.connected

@[simp] theorem mirror_head (a) : G.mirror.head a = G.head a := rfl
@[simp] theorem mirror_tail (a) : G.mirror.tail a = G.tail a := rfl
@[simp] theorem mirror_H : G.mirror.H = G.H := rfl

theorem mirror_step (a) : G.mirror.step a = rev (G.prev (rev a)) := rfl

end DFlat.Plane.Rotation
