import DFlat.TraceExamples
import DFlat.Extension
import DFlat.Order

/-! Three concrete consequences. The hypothesis Noninterleaving only concerns
the exterior and its boundary order. There is no hypothesis on the tables,
generated color witnesses, matching enumeration or switch network. -/
namespace DFlat.Examples
open Outside

def Reinserts (g : Trace.Patch) (n : Nat) : Prop :=
  ∀ {V : Type} (H : V → V → Prop) (a : V) (vs : List V) (c : V → Color),
    (a::vs).length = g.ring → Edges H (chain a vs a) →
    Noninterleaving H (chain a vs a) → Coloring H c →
    ∃ d, Reaches H n c d ∧ Coloring H d ∧ Extends g (a::vs) d

theorem reinserts_of_certified {g n} (h : Trace.Certified g n) : Reinserts g n :=
  fun _ _ _ _ len he hp hc => reinsert h len he hp hc

theorem D0000.reinserts : Reinserts D0000.patch 5 :=
  reinserts_of_certified D0000.trace_game

theorem D0001.reinserts : Reinserts D0001.patch 6 :=
  reinserts_of_certified D0001.trace_game

theorem D0002.reinserts : Reinserts D0002.patch 7 :=
  reinserts_of_certified D0002.trace_game

/-- Color-independent version for finite graphs. Only disk separation
and the presence of the boundary walk are required of the exterior. -/
def ReinsertsInDisk (g : Trace.Patch) (n : Nat) : Prop :=
  ∀ {k : Nat} (H : Fin k → Fin k → Prop) (a : Fin k) (vs : List (Fin k)),
    (a::vs).length = g.ring → Edges H (chain a vs a) → DiskOrder H (chain a vs a) →
    ∀ c, Coloring H c → ∃ d, Reaches H n c d ∧ Coloring H d ∧ Extends g (a::vs) d

theorem Reinserts.inDisk {g n} (h : Reinserts g n) : ReinsertsInDisk g n :=
  fun H a vs len edges order c hc => h H a vs c len edges
    (noninterleaving_of_disk edges order) hc

theorem D0000.disk : ReinsertsInDisk D0000.patch 5 := D0000.reinserts.inDisk
theorem D0001.disk : ReinsertsInDisk D0001.patch 6 := D0001.reinserts.inDisk
theorem D0002.disk : ReinsertsInDisk D0002.patch 7 := D0002.reinserts.inDisk

end DFlat.Examples
