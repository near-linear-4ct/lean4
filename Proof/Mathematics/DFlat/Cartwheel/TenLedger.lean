import DFlat.Cartwheel.Minor
import DFlat.Cartwheel.TenBlocks
import PlanIndex

namespace DFlat.Cartwheel.Tree
open Rules Rules.Wheel

/-- One row per neighboring vertex. The two directions use a shared
lookup table of eligible endpoint degrees. -/
def ledger (w : List Nat) : Ledger :=
  (rim w.length).map fun i =>
    (compileRow (Minor.applyFast false w i 0),
      payment (Minor.applyFast true w 0 i))

theorem ledger_eq (w : List Nat) :
    ledger w = (rim w.length).map (fun i =>
      (compileRow (Minor.income w i), payment (Minor.payment w i))) := by
  simp only [ledger, Minor.applyFast_eq, Minor.income, Minor.payment]

end DFlat.Cartwheel.Tree
