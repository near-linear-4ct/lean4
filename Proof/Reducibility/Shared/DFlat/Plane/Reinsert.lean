import DFlat.Plane.Component
import DFlat.Reinsertion

/-! Reinsertion on a face of a combinatorial plane map. No hypothesis
about Kempe components, their order, or choice of a matching remains. -/
namespace DFlat
open Outside

def FaceReducible (g : Trace.Patch) (steps : Nat) : Prop :=
  ∀ {k : Nat} (H : Fin k → Fin k → Prop) (a : Fin k) (vs : List (Fin k)),
    (a::vs).length = g.ring → Plane.Facial H (chain a vs a) →
    ∀ c, Coloring H c →
      ∃ d, Reaches H steps c d ∧ Coloring H d ∧ Extends g (a::vs) d

theorem Trace.Certified.onFace {g steps} (cert : Trace.Certified g steps) :
    FaceReducible g steps := by
  intro k H a vs len face c hc
  obtain ⟨he,hd⟩ := face.properties
  exact reinsert cert len he (noninterleaving_of_disk he hd) hc

theorem Examples.D0000.onFace : FaceReducible Examples.D0000.patch 5 :=
  Examples.D0000.trace_game.onFace

theorem Examples.D0001.onFace : FaceReducible Examples.D0001.patch 6 :=
  Examples.D0001.trace_game.onFace

theorem Examples.D0002.onFace : FaceReducible Examples.D0002.patch 7 :=
  Examples.D0002.trace_game.onFace

end DFlat
