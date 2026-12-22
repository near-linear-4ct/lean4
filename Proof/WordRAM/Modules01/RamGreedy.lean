import RamPacket
import DFlat.Find.Pack

/-! Greedy selection can process each group by choosing the first
unblocked entry when all entries in that group share a vertex. -/

namespace DFlat.Ram.Local

structure Entry (N : ℕ) where
  use : List (Fin N)
  marks : List (Fin N)
  data : List ℕ

variable {N : ℕ}

def chooseOne (l : List (Entry N)) (blocked : Fin N → Bool) : Option (Entry N) :=
  l.find? (fun a => !(a.use.any blocked))

def advance (blocked : Fin N → Bool) (o : Option (Entry N)) : Fin N → Bool :=
  match o with
  | none => blocked
  | some a => a.marks.foldl Find.add blocked

def chooseMany : List (List (Entry N)) → (Fin N → Bool) → List (Entry N)
  | [], _ => []
  | g :: gs, blocked =>
    let o := chooseOne g blocked
    o.toList ++ chooseMany gs (advance blocked o)

variable {α : Type} (G : Charge.Graph N) (vs : α → List (Fin N)) (entry : α → Entry N)

private theorem greedy_skip (g rest : List α) (blocked : Fin N → Bool)
    (hit : ∀ a ∈ g, (vs a).any blocked = true) :
    Find.greedy G vs (g ++ rest) blocked = Find.greedy G vs rest blocked := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    rw [List.cons_append, Find.greedy, ite_eq_left (hit a List.mem_cons_self)]
    exact ih fun b hb => hit b (List.mem_cons_of_mem _ hb)

private theorem greedy_group (g rest : List α) (blocked : Fin N → Bool) (x : Fin N)
    (use : ∀ a ∈ g, (entry a).use = vs a)
    (marks : ∀ a ∈ g, ∀ y, y ∈ (entry a).marks ↔ y ∈ Find.mark G vs a)
    (shared : ∀ a ∈ g, x ∈ vs a) :
    (Find.greedy G vs (g ++ rest) blocked).map entry =
      let o := chooseOne (g.map entry) blocked
      o.toList ++ (Find.greedy G vs rest (advance blocked o)).map entry := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    have choice : chooseOne ((a :: g).map entry) blocked =
        if (vs a).any blocked then chooseOne (g.map entry) blocked else some (entry a) := by
      cases bit : (vs a).any blocked <;>
        simp [chooseOne, use a List.mem_cons_self, bit]
    rw [List.cons_append, Find.greedy, choice]
    cases (vs a).any blocked with
    | true =>
      simp only [↓reduceIte]
      exact ih (fun b hb => use b (List.mem_cons_of_mem _ hb))
        (fun b hb => marks b (List.mem_cons_of_mem _ hb))
        (fun b hb => shared b (List.mem_cons_of_mem _ hb))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have blockedX : ((Find.mark G vs a).foldl Find.add blocked) x = true :=
        (Find.mem_add _ _ _).mpr (.inr (List.mem_flatMap.mpr
          ⟨x, shared a List.mem_cons_self, List.mem_cons_self⟩))
      have rejected (b : α) (hb : b ∈ g) :
          (vs b).any ((Find.mark G vs a).foldl Find.add blocked) = true :=
        List.any_eq_true.mpr ⟨x, shared b (List.mem_cons_of_mem _ hb), blockedX⟩
      have advance_eq :
          advance blocked (some (entry a)) = (Find.mark G vs a).foldl Find.add blocked := by
        funext y
        change ((entry a).marks.foldl Find.add blocked) y = _
        apply Bool.eq_iff_iff.mpr
        rw [Find.mem_add, Find.mem_add, marks a List.mem_cons_self y]
      rw [greedy_skip G vs g rest _ rejected, advance_eq]
      rfl

theorem chooseMany_eq_greedy (groups : List (List α)) (blocked : Fin N → Bool)
    (use : ∀ a ∈ groups.flatten, (entry a).use = vs a)
    (marks : ∀ a ∈ groups.flatten, ∀ x, x ∈ (entry a).marks ↔ x ∈ Find.mark G vs a)
    (shared : ∀ g ∈ groups, ∃ x, ∀ a ∈ g, x ∈ vs a) :
    (Find.greedy G vs groups.flatten blocked).map entry =
      chooseMany (groups.map (List.map entry)) blocked := by
  induction groups generalizing blocked with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨x, center⟩ := shared g List.mem_cons_self
    rw [List.flatten_cons, List.map_cons, chooseMany, greedy_group G vs entry g gs.flatten blocked x
      (fun a ha => use a (List.mem_append_left _ ha))
      (fun a ha => marks a (List.mem_append_left _ ha)) center]
    exact congrArg (fun l => (chooseOne (g.map entry) blocked).toList ++ l)
      (ih _ (fun a ha => use a (List.mem_append_right _ ha))
        (fun a ha => marks a (List.mem_append_right _ ha))
        (fun g hg => shared g (List.mem_cons_of_mem _ hg)))

end DFlat.Ram.Local
