import Twelve
import DFlat.Rules.FiveData
import DFlat.Rules.Alignment

namespace DFlat.Structure
open Plane Plane.Rotation Charge Rules

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- The two possible readings of all cyclic lists are checked for
each of the ten catalogue entries needed by the heavy transfers. -/
noncomputable def checked_five (i : Fin 8202) :=
  Star.check (catalogue i) (base i) (start i) (rest i) &&
  Star.check (catalogue i) ((base i).map List.reverse) (start i) (rest i)

theorem checked_five_used (i : Fin 8202) (hi : i.val ∈ used5) : checked_five i = true := by
  have which : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 17 ∨ i = 19 ∨ i = 20 ∨ i = 22 ∨ i = 26 ∨ i = 29 ∨ i = 40 ∨ i = 41 ∨ i = 43 ∨ i = 44 ∨ i = 46 ∨ i = 47 ∨ i = 50 ∨ i = 51 ∨ i = 73 ∨ i = 79 ∨ i = 103 ∨ i = 331 ∨ i = 332 ∨ i = 632 ∨ i = 2822 ∨ i = 2823 ∨ i = 3210 ∨ i = 3444 := by
    simp only [used5,List.mem_cons,List.not_mem_nil,or_false] at hi
    simp only [Fin.ext_iff]
    exact hi
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {p : PC} {m : Copy} {x y : Fin (n+1)} {F : Nat → Fin (n+1)} {i : Fin 8202}

theorem checked_five_orders (usedAt : i.val ∈ used5)
    (c : EmbeddedCopy t p x y F catalogue base i m) :
    Star.check (catalogue i) m.orders (start i) (rest i) = true := by
  have ok := Bool.and_eq_true_iff.mp (checked_five_used i usedAt)
  rcases c.order with eq|eq
  · rw [eq]; exact ok.1
  · rw [eq]; exact ok.2

end DFlat.Structure
