import DFlat.Plane.Exact
namespace DFlat.Plane

open Outside
variable {n e f : Nat}

def mark (l : List (Dart e)) (a : Dart e) : Bool := decide (a ∈ l)

namespace Rotation
variable {G : Rotation n e f} {a b : Dart e} {xs : List (Dart e)}

/-- Start just after traversing a and follow the face through the given
darts, ending just after traversing b. -/
def Along (G : Rotation n e f) (a : Dart e) : List (Dart e) → Dart e → Prop
  | [], b => a = b
  | x::xs, b => G.step a = x ∧ G.Along x xs b

/-- Start anywhere on a face, traverse it once, with no duplicate dart.
A bridge can and does occur in both directions on a face. -/
def Face (G : Rotation n e f) (ds : List (Dart e)) :=
  ds.Nodup ∧ ∃ x rest, ds = x::rest ∧ G.Along x (rest ++ [x]) x

theorem Along.same (p : G.Along a xs b) (d) (hd : d ∈ xs) : G.face d = G.face a := by
  induction xs generalizing a with
  | nil => contradiction
  | cons x xs ih =>
    rw [Along] at p
    have hx := (congrArg G.face p.1.symm).trans (G.stays a)
    rcases List.mem_cons.mp hd with rfl|hd
    · exact hx
    · exact (ih p.2 hd).trans hx

theorem Along.before (p : G.Along a xs b) (d) (hd : G.step d ∈ xs) :
    d = a ∨ d ∈ xs := by
  induction xs generalizing a with
  | nil => contradiction
  | cons x xs ih =>
    rw [Along] at p
    rcases List.mem_cons.mp hd with h|h
    · exact Or.inl (G.injective d a (h.trans p.1.symm))
    · exact Or.inr (List.mem_cons.mpr (ih p.2 h))

theorem Along.after (p : G.Along a xs b) (d) (hd : d ∈ xs) (hne : d ≠ b) :
    G.step d ∈ xs := by
  induction xs generalizing a with
  | nil => contradiction
  | cons x xs ih =>
    rw [Along] at p
    rcases List.mem_cons.mp hd with rfl|h
    · cases xs with
      | nil => exact False.elim (hne p.2)
      | cons y ys =>
        rw [Along] at p
        rw [p.2.1]
        simp
    · exact List.mem_cons_of_mem _ (ih p.2 h)

theorem Along.stable (p : G.Along a xs b) (d) (hne : d ≠ a) (hne' : d ≠ b) :
    mark xs d = mark xs (G.step d) := by
  unfold mark
  exact decide_eq_decide.mpr ⟨fun h => p.after d h hne',fun h => (p.before d h).resolve_left hne⟩

theorem Along.extract {y z : Dart e} {pre mid post : List (Dart e)}
    (h : G.Along a (pre ++ y :: (mid ++ z :: post)) b) :
    G.Along y (mid ++ [z]) z := by
  induction pre generalizing a with
  | cons x pre ih =>
    rw [List.cons_append, Along] at h
    exact ih h.2
  | nil =>
    rw [List.nil_append,Along] at h
    have t := h.2
    clear h
    induction mid generalizing y with
    | nil => simp only [List.nil_append, Along] at *; exact ⟨t.1,trivial⟩
    | cons x mid ih =>
      rw [List.cons_append, Along] at t ⊢
      exact ⟨t.1,ih t.2⟩

theorem Face.closed_path (h : G.Face xs) : ∃ x, G.Along x xs x := by
  obtain ⟨_,a,rest,rfl,ha⟩ := h
  suffices ∀ y l, G.Along y (l ++ [a]) a → ∃ z, G.Along y l z ∧ G.step z = a by
    obtain ⟨z,hz,he⟩ := this a rest ha
    exact ⟨z,he,hz⟩
  intro y l
  induction l generalizing y with
  | nil =>
    intro h
    rw [List.nil_append, Along] at h
    exact ⟨y,rfl,h.1⟩
  | cons x l ih =>
    intro h
    rw [List.cons_append, Along] at h
    obtain ⟨z,hz,he⟩ := ih x h.2
    exact ⟨z,⟨h.1,hz⟩,he⟩

private theorem across_cons {x : Dart e} (h : x ∉ xs) :
    across (mark (x::xs)) =
      fun j => decide (j=x.1) ^^ across (mark xs) j := by
  have eq (y : Dart e) : mark (x::xs) y = (decide (y=x) ^^ mark xs y) := by
    by_cases a : y=x
    · subst y; simp [mark,h]
    · simp [mark,a]
  funext j
  unfold across
  rw [eq,eq,xor_pair]
  obtain ⟨k,d⟩ := x
  cases d <;> simp

/-- A segment of a facial walk is a chain over F₂, even if an edge
appears in both directions. Only its two end vertices have odd parity. -/
theorem Along.ends (p : G.Along a xs b) (hn : xs.Nodup) (v : Fin (n+1)) :
    G.boundary (across (mark xs)) v = (decide (G.head a=v) ^^ decide (G.head b=v)) := by
  induction xs generalizing a with
  | nil =>
    change a=b at p
    subst b
    simp [boundary,across,mark,parity_zero]
  | cons x xs ih =>
    rw [Along] at p
    rw [List.nodup_cons] at hn
    rw [across_cons hn.1,G.boundary_add,G.boundary_single,ih p.2 hn.2,incident,xor_cancel]
    have eq : G.tail x = G.head a := (congrArg G.tail p.1.symm).trans (G.follows a)
    rw [eq]

end Rotation
end DFlat.Plane
