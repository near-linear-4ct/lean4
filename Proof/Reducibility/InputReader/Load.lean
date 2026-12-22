import Lean
import RoutingMasks

open Lean Elab Term

namespace DFlat.RoutingInput

/-- Each Wires module uses one ring. Keep its candidate data in memory during
elaboration so that all declarations take their values from one run. -/
initialize cache : IO.Ref (Option (Nat × RoutingMasks.Data)) ← IO.mkRef none

private def dataFor (ring : Nat) : TermElabM RoutingMasks.Data := do
  unless 6 ≤ ring && ring ≤ 18 do
    throwError "routing data is defined for ring sizes 6 through 18"
  if let some (previous, data) ← cache.get then
    if previous == ring then
      return data
  cache.set none
  let data := RoutingMasks.generate ring
  cache.set (some (ring, data))
  return data

-- Replaying the proof uses the numerals from the compiled Wires module.
elab "routingMask% " kind:ident ring:num layer:num : term => do
  let data ← dataFor ring.getNat
  let masks ← match kind.getId with
    | `conversion => pure data.conversion
    | `permutation => pure data.permutation
    | _ => throwError "expected conversion or permutation"
  let some value := masks[layer.getNat]? | throwError "routing layer out of range"
  return mkRawNatLit value

elab "routingPlane% " ring:num vertex:num bit:num : term => do
  let data ← dataFor ring.getNat
  let plane ← match bit.getNat with
    | 1 => pure data.firstPlane
    | 2 => pure data.secondPlane
    | _ => throwError "expected plane 1 or 2"
  let some value := plane[vertex.getNat]? | throwError "routing vertex out of range"
  return mkRawNatLit value

end DFlat.RoutingInput
