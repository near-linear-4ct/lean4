import Routes6
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires6 Routes6
namespace Bench.D0000
namespace D0000
noncomputable def patch : Patch := ⟨6, 4, [(0, 1), (0, 5), (0, 8), (1, 2), (1, 7), (1, 8), (2, 3), (2, 6), (2, 7), (3, 4), (3, 6), (4, 5), (4, 6), (4, 9), (5, 8), (5, 9), (6, 7), (6, 9), (7, 8), (7, 9), (8, 9)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 14], [[1, 2, 14]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 18], [[4, 5, 18]]⟩,
  ⟨[(0, 2)], 2, [15, 19], [[18, 19, 20], [14, 15, 20]]⟩,
  ⟨[(2, 3)], 1, [11, 13], [[11, 13, 15]]⟩,
  ⟨[(2, 3)], 2, [12, 16], [[12, 13, 17], [16, 17, 19]]⟩,
  ⟨[(0, 3)], 2, [3, 7], [[3, 4, 8], [7, 8, 16]]⟩,
  ⟨[(0, 3)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(0, 1), (2, 3), (3, 4)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 17, 4, 8777],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [], [], [], [10], [], [], [2], [], [1], [], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6], [2, 3], [0, 1, 4], [9, 10], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5, 7, 9, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0000


open D0000
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step5 : checkChunk gs net (validMask gs) 5 init = true := by decide +kernel
theorem v5 : Verified gs net init 5 (validMask gs) :=
  chunk_verified (n:=5) good perm v0 step5
theorem result : Certified patch 5 := DFlat.Cache.certify LocalDB.valid program_ok routing v5
#print axioms result
end Bench.D0000
end
