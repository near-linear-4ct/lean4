import DFlat.Generic.Bridge
import DFlat.Generic.First
import DFlat.Examples

/-! The same finite games as the small exhaustive fixtures. The checks
below use no per-coloring witnesses, no checkpoint, and no width bound. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace DFlat.Examples
open DFlat.Slice

namespace D0000
open DFlat.Frontiers.D0000
abbrev patch := Frontiers.D0000.patch

theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
theorem routing : Routing 6 layout convert cyclic where
  layout := layout_ok
  conversion := conversion_ok
  switches := wires_ok
  image := by decide +kernel
  lanes := by decide +kernel
  cycle := by decide +kernel

theorem matches_seed : Slice.seed events convert = x0 := by decide +kernel
theorem all_steps : checkChunk layout cyclic (validMask layout) 5 (Slice.seed events convert) = true :=
  by decide +kernel
theorem trace_game : Trace.Certified patch 5 := certify_chunk program_ok routing all_steps
end D0000

namespace D0001
open DFlat.Frontiers.D0001
abbrev patch := Frontiers.D0001.patch

theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
theorem routing : Routing 7 layout convert cyclic where
  layout := layout_ok
  conversion := conversion_ok
  switches := wires_ok
  image := by decide +kernel
  lanes := by decide +kernel
  cycle := by decide +kernel

theorem matches_seed : Slice.seed events convert = x0 := by decide +kernel
theorem all_steps : checkChunk layout cyclic (validMask layout) 6 (Slice.seed events convert) = true :=
  by decide +kernel
theorem trace_game : Trace.Certified patch 6 := certify_chunk program_ok routing all_steps
end D0001

namespace D0002
open DFlat.Frontiers.D0002
abbrev patch := Frontiers.D0002.patch

theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
theorem routing : Routing 8 layout convert cyclic where
  layout := layout_ok
  conversion := conversion_ok
  switches := wires_ok
  image := by decide +kernel
  lanes := by decide +kernel
  cycle := by decide +kernel

theorem matches_seed : Slice.seed events convert = x0 := by decide +kernel
theorem all_steps : checkChunk layout cyclic (validMask layout) 7 (Slice.seed events convert) = true :=
  by decide +kernel
theorem trace_game : Trace.Certified patch 7 := certify_chunk program_ok routing all_steps
end D0002

end DFlat.Examples
