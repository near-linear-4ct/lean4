import DFlat.Flat.Stage

namespace DFlat.Flat
open Plane Rules Cartwheel

def acceptCuts (t : Test) (s : State) :=
  (Rules.Wheel.rim s.word.length).all fun j =>
    !s.heavy j || t.check false s (Edge.labels s.word j true)

def screenCached (t : Test) : Option (List Nat) → List State → Nat → List State → Bool
  | _, [], _, ys => ys.isEmpty
  | previous, x::xs, code, ys =>
    ((previous == some x.word || Edge.soundWord x.word) && acceptCuts t x) &&
    (if code%16 = 0 then
      match ys with
      | [] => false
      | y::zs => (x.word == y.word && x.bits == y.bits) && screenCached t (some x.word) xs (code/16) zs
    else x.cutAt t (code%16) && screenCached t (some x.word) xs (code/16) ys)

theorem screenCached_sound {previous : Option (List Nat)} {t : Test} {xs ys : List State}
    {code : Nat} (valid : ∀ w, previous = some w → Edge.soundWord w = true)
    (h : screenCached t previous xs code ys = true) : screen t xs code ys = true := by
  induction xs generalizing previous code ys with
  | nil => exact h
  | cons x xs ih =>
    rw [screenCached.eq_def] at h
    rw [screen.eq_def]
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨w,c⟩ := Bool.and_eq_true_iff.mp a
    have good : Edge.soundWord x.word = true :=
      (Bool.or_eq_true_iff.mp w).elim (fun cached => valid _ (beq_iff_eq.mp cached)) id
    have accept : x.accept t = true := Bool.and_eq_true_iff.mpr ⟨good,c⟩
    have next : ∀ w, some x.word = some w → Edge.soundWord w = true :=
      fun _ eq => Option.some.inj eq ▸ good
    refine Bool.and_eq_true_iff.mpr ⟨accept,?_⟩
    by_cases zero : code % 16 = 0 <;> simp only [zero, ite_true, ite_false] at b ⊢
    · cases ys with
      | nil => exact b
      | cons y zs =>
        obtain ⟨same,tail⟩ := Bool.and_eq_true_iff.mp b
        exact Bool.and_eq_true_iff.mpr ⟨same,ih next tail⟩
    · obtain ⟨cut,tail⟩ := Bool.and_eq_true_iff.mp b
      exact Bool.and_eq_true_iff.mpr ⟨cut,ih next tail⟩

theorem checkedCached {t : Test} {xs ys} (code)
    (ok : screenCached t none xs code ys = true) : Stage t xs ys :=
  checked code (screenCached_sound (by simp) ok)

end DFlat.Flat
