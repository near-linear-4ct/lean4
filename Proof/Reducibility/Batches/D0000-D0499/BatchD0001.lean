import Routes7
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires7 Routes7
namespace Bench.D0001
namespace D0001
noncomputable def patch : Patch := ⟨7, 4, [(0, 1), (0, 6), (0, 7), (1, 2), (1, 7), (1, 10), (2, 3), (2, 9), (2, 10), (3, 4), (3, 9), (4, 5), (4, 8), (4, 9), (5, 6), (5, 8), (6, 7), (6, 8), (7, 8), (7, 10), (8, 9), (8, 10), (9, 10)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 16], [[1, 2, 16]]⟩,
  ⟨[(0, 1)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[], 1, [5, 19], [[4, 5, 19]]⟩,
  ⟨[(0, 2)], 2, [17, 21], [[18, 19, 21], [16, 17, 18]]⟩,
  ⟨[], 1, [20, 22], [[20, 21, 22]]⟩,
  ⟨[(0, 3)], 2, [3, 7], [[3, 5, 8], [7, 8, 22]]⟩,
  ⟨[(2, 4)], 1, [14, 15], [[14, 15, 17]]⟩,
  ⟨[(0, 4)], 2, [11, 13], [[11, 12, 15], [12, 13, 20]]⟩,
  ⟨[(2, 4)], 2, [6, 9], [[6, 7, 10], [9, 10, 13]]⟩,
  ⟨[(0, 1), (1, 3), (2, 4), (3, 5)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 4681, 137, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [], [], [11], [], [], [], [5], [], [0], [], [], [0, 1], [], [2], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 4], [0, 1, 3, 5, 6, 7, 8, 10, 11], [10, 11], [0, 1, 3], [0, 1, 3, 5, 6, 7], [5, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0001


open D0001
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step6 : checkChunk gs net (validMask gs) 6 init = true := by decide +kernel
theorem v6 : Verified gs net init 6 (validMask gs) :=
  chunk_verified (n:=6) good perm v0 step6
theorem result : Certified patch 6 := DFlat.Cache.certify LocalDB.valid program_ok routing v6
#print axioms result
end Bench.D0001
end
