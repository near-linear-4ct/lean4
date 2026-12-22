import Twelve
import DFlat.Rules.High
import DFlat.Rules.Alignment

namespace DFlat.Structure
open Plane Plane.Rotation Charge Rules

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- The two possible readings of all cyclic lists are checked for
each of the ten catalogue entries needed by the heavy transfers. -/
noncomputable def oriented (i : Fin 8202) :=
  Star.check (catalogue i) (standard i) (start i) (rest i) &&
  Star.check (catalogue i) ((standard i).map List.reverse) (start i) (rest i)

theorem oriented_used (i : Fin 8202) (hi : i.val ∈ used) : oriented i = true := by
  have which : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 5 ∨ i = 10 ∨ i = 40 ∨ i = 44 ∨ i = 46 ∨
      i = 47 ∨ i = 50 := by
    simp only [used,List.mem_cons,List.not_mem_nil,or_false] at hi
    simp only [Fin.ext_iff]
    exact hi
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {p : PC} {m : Copy} {x y : Fin (n+1)} {F : Nat → Fin (n+1)} {i : Fin 8202}

theorem checked_orders (usedAt : i.val ∈ used)
    (c : EmbeddedCopy t p x y F catalogue standard i m) :
    Star.check (catalogue i) m.orders (start i) (rest i) = true := by
  have ok := Bool.and_eq_true_iff.mp (oriented_used i usedAt)
  rcases c.order with eq|eq
  · rw [eq]; exact ok.1
  · rw [eq]; exact ok.2

end DFlat.Structure
