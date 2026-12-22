import RamGenerate
import RamPacket
import RamBatchWords

/-! All descriptors are fixed before the input graph. At each vertex
emit one cycle block followed by one block for each descriptor. The
separator also represents empty blocks, so any column can be recovered. -/
namespace DFlat.Ram.Local
open Plane DFlat.Ram.Probe Physical GraphMinor.Compute Structure Trace
noncomputable section
variable {P : Site → Prop} {u : Site → List ℕ}

theorem emitPacket (p : Block model P u) : Block model P (fun i => packet (u i)) := by
  let encode := fun es : List Expr => es.flatMap (fun e => [Expr.const 1,e]) ++ [Expr.const 0]
  apply Plan.map p encode
  intro i es _ rel
  have one : Has model i (.const 1) 1 := GraphMinor.Compute.PlanarityRam.eval_const (model.wide i)
  have zero : Has model i (.const 0) 0 :=
    GraphMinor.Compute.PlanarityRam.eval_const (by have := model.wide i;omega)
  change List.Forall₂ (Has model i) (encode es) (packet (u i))
  generalize u i = list at rel ⊢
  induction rel with
  | nil => exact .cons zero .nil
  | cons h _ ih => exact .cons one (.cons h ih)

def batch (ds : List Descriptor) : Stream :=
  fun r x => (blocksAt ds r x).flatMap packet

theorem batch_observable (ds : List Descriptor) : Observable (batch ds) := by
  intro P x seed
  have runs (d : Descriptor) (_ : d ∈ ds) :=
    emitPacket (seed.patches d.belt)
  have rest := outputList ds (words:=fun i d => packet (patchWords (row i) d.g d.a d.l (x i))) runs
  apply sameBlock ((emitPacket seed.cycles).append rest)
  intro i _
  simp only [batch,blocksAt,List.flatMap_cons,List.flatMap_map,cycleWords_row,
    patchWords_row]

theorem batch_linear (ds : List Descriptor) : FromArrays (batch ds) :=
  from_arrays (batch_observable ds)

theorem decoded {n m f} {G : Rotation n m f} (ds : List Descriptor) (r : G.Rows) :
    decodePackets ((List.finRange (n+1)).flatMap (batch ds r)) =
      (List.finRange (n+1)).flatMap (blocksAt ds r) := by
  rw [← decodePackets_flatMap ((List.finRange (n+1)).flatMap (blocksAt ds r)),
    List.flatMap_assoc]
  rfl

#print axioms batch_linear
end
end DFlat.Ram.Local
