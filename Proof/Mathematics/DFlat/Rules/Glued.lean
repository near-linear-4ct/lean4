import DFlat.Rules.Obstruction
import DFlat.Rules.Cycle

namespace DFlat.Rules
open Plane Structure Trace

variable {n e f : Nat} {M : Plane.Rotation n e f}

structure Glued (h : M.Triangulated) (p : PC) (u v : Fin (n+1)) (F : Nat → Fin (n+1)) : Prop where
  source : F p.source = u
  target : F p.target = v
  degree : p.Respects (h.graph.degree ∘ F)
  edge : ∀ i j, j ≠ 0 → j ∈ (p.rule.row i).ns → M.H (F i) (F j)
  turn : ∀ i j k, j ≠ 0 → k ≠ 0 → p.rule.spin false i j = k → Rotation.Turn M (F i) (F j) (F k)
  near : ∀ i, p.Label i → h.graph.Ext v 2 (F i)

def Ordered (entries : Fin 8202 → List (List Nat)) (i : Fin 8202) (m : Copy) : Prop :=
  m.orders = entries i ∨ m.orders = (entries i).map List.reverse

structure EmbeddedCopy (h : M.Triangulated) (p : PC) (u v : Fin (n+1)) (F : Nat → Fin (n+1))
    (catalogue : Fin 8202 → Patch) (entries : Fin 8202 → List (List Nat)) (i : Fin 8202)
    (m : Copy) : Prop where
  glued : Glued h p u v F
  occurs : Occurs (catalogue i) p (h.graph.degree ∘ F) m
  order : Ordered entries i m
  ball : ∀ x, Internal (catalogue i) x → h.graph.Ball v 2 (F (m.atV x))

end DFlat.Rules
