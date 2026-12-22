import RamPeel
import GraphMinor.Compute.Logic

/-! Mutable RAM tables for a leaf-peeling state. -/

namespace DFlat.Ram.Peel
open GraphMinor.Compute

structure Memory {N m : Nat} (T : Tree N m) (p : Status N m) (s : State) : Prop where
  root : s.regs 610 = T.root.val
  degreeLength : (s.arrs 610).length = N
  weightLength : (s.arrs 611).length = N
  degree : ∀ v : Fin N, (s.arrs 610)[v.val]? = some (Peel.degree T p.remaining v)
  weight : ∀ v : Fin N, (s.arrs 611)[v.val]? = some (Peel.weight T p.remaining v)
  queueLength : (s.arrs 612).length = N
  head : s.regs 618 = p.output.length
  tail : s.regs 619 = p.output.length+p.pending.length
  pending : ∀ i : Fin p.pending.length, (s.arrs 612)[p.output.length+i.val]? = some p.pending[i.val].val
  edgeLength : (s.arrs 613).length = m
  childLength : (s.arrs 614).length = m
  parentLength : (s.arrs 615).length = m
  edge : ∀ i : Fin p.output.length, (s.arrs 613)[i.val]? = some (p.output.get i).val
  child : ∀ i : Fin p.output.length, (s.arrs 614)[i.val]? = some (T.child (p.output.get i)).val
  parent : ∀ i : Fin p.output.length, (s.arrs 615)[i.val]? = some (T.parent (p.output.get i)).val

end DFlat.Ram.Peel
