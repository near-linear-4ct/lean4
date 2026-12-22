import Routes9
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires9 Routes9
namespace Bench.D0045
namespace D0045
noncomputable def patch : Patch := ⟨9, 6, [(0, 1), (0, 8), (0, 14), (1, 2), (1, 11), (1, 14), (2, 3), (2, 11), (2, 12), (3, 4), (3, 9), (3, 12), (4, 5), (4, 9), (5, 6), (5, 9), (5, 10), (6, 7), (6, 10), (7, 8), (7, 10), (7, 13), (8, 13), (8, 14), (9, 10), (9, 12), (9, 13), (10, 13), (11, 12), (11, 13), (11, 14), (12, 13), (13, 14)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 23], [[1, 2, 23]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 30], [[4, 5, 30]]⟩,
  ⟨[(0, 2)], 2, [22, 29], [[29, 30, 32], [22, 23, 32]]⟩,
  ⟨[], 1, [28, 31], [[28, 29, 31]]⟩,
  ⟨[(0, 4)], 2, [3, 8], [[7, 8, 28], [3, 4, 7]]⟩,
  ⟨[(2, 4)], 1, [19, 21], [[19, 21, 22]]⟩,
  ⟨[], 1, [20, 27], [[20, 21, 27]]⟩,
  ⟨[(0, 5)], 2, [24, 25], [[25, 26, 31], [24, 26, 27]]⟩,
  ⟨[(5, 6)], 1, [15, 16], [[15, 16, 24]]⟩,
  ⟨[(0, 6)], 2, [14, 17], [[14, 16, 18], [17, 18, 20]]⟩,
  ⟨[(2, 6), (5, 7)], 2, [6, 10], [[10, 11, 25], [6, 8, 11]]⟩,
  ⟨[(0, 6)], 2, [9, 12], [[9, 10, 13], [12, 13, 15]]⟩,
  ⟨[(0, 1), (1, 3), (2, 3), (3, 6), (4, 7), (5, 6)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1097, 70217, 17, 265, 2249289, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [], [], [], [17], [], [12], [], [], [], [3], [], [0], [], [0, 1], [], [], [4], [], [4, 5], [], [10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [0, 1, 6], [2, 3], [0, 1, 4, 5, 6, 8, 9], [4, 5, 9], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0045


open D0045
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
end Bench.D0045
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires9 Routes9
namespace Bench.D0041
namespace D0041
noncomputable def patch : Patch := ⟨9, 7, [(0, 1), (0, 8), (0, 15), (1, 2), (1, 12), (1, 15), (2, 3), (2, 12), (2, 13), (3, 4), (3, 13), (4, 5), (4, 9), (4, 13), (4, 14), (5, 6), (5, 9), (5, 11), (6, 7), (6, 11), (7, 8), (7, 10), (7, 11), (8, 10), (8, 14), (8, 15), (9, 10), (9, 11), (9, 14), (10, 11), (10, 14), (12, 13), (12, 14), (12, 15), (13, 14), (14, 15)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [6, 8, 10], [[6, 8, 10]]⟩,
  ⟨[(1, 2)], 1, [7, 31], [[7, 8, 31]]⟩,
  ⟨[], 1, [32, 34], [[31, 32, 34]]⟩,
  ⟨[(1, 3)], 2, [9, 14], [[13, 14, 34], [9, 10, 13]]⟩,
  ⟨[(2, 4)], 1, [3, 4], [[3, 4, 7]]⟩,
  ⟨[(1, 4)], 2, [5, 35], [[32, 33, 35], [4, 5, 33]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 35]]⟩,
  ⟨[], 1, [2], [[1, 2, 25]]⟩,
  ⟨[(4, 5)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(4, 5)], 1, [23, 30], [[23, 24, 30]]⟩,
  ⟨[(2, 5)], 2, [12, 26], [[26, 28, 30], [12, 14, 28]]⟩,
  ⟨[(5, 6)], 1, [11, 16], [[11, 12, 16]]⟩,
  ⟨[(5, 6)], 2, [17, 29], [[16, 17, 27], [26, 27, 29]]⟩,
  ⟨[(2, 6)], 2, [20, 22], [[20, 21, 23], [21, 22, 29]]⟩,
  ⟨[(2, 6)], 2, [15, 18], [[18, 19, 22], [15, 17, 19]]⟩,
  ⟨[(0, 4), (2, 4), (4, 5), (5, 6), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 2394697, 133705, 17, 265, 16969, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [], [], [], [10], [], [15], [], [], [20], [], [], [17, 20], [], [], [6], [], [], [1], [], [], [0, 1], [2], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20], [0, 1, 3, 4, 5, 6], [4, 6], [8], [0, 1, 3], [0, 1, 3, 4, 5, 6, 7, 8], [15, 19], [15, 16, 17, 18, 19, 20], [10, 14], [16, 17, 20], [10, 13, 14, 15, 16, 17, 18, 19, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0041


open D0041
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step7 : checkChunk gs net (validMask gs) 7 init = true := by decide +kernel
theorem v7 : Verified gs net init 7 (validMask gs) :=
  chunk_verified (n:=7) good perm v0 step7
theorem result : Certified patch 7 := DFlat.Cache.certify LocalDB.valid program_ok routing v7
#print axioms result
end Bench.D0041
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires9 Routes9
namespace Bench.D0044
namespace D0044
noncomputable def patch : Patch := ⟨9, 6, [(0, 1), (0, 8), (0, 14), (1, 2), (1, 10), (1, 14), (2, 3), (2, 10), (2, 13), (3, 4), (3, 12), (3, 13), (4, 5), (4, 12), (5, 6), (5, 9), (5, 12), (6, 7), (6, 9), (6, 11), (7, 8), (7, 11), (8, 11), (8, 14), (9, 11), (9, 12), (9, 13), (10, 11), (10, 13), (10, 14), (11, 13), (11, 14), (12, 13)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 23], [[1, 2, 23]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 29], [[4, 5, 29]]⟩,
  ⟨[(0, 2)], 2, [22, 27], [[22, 23, 31], [27, 29, 31]]⟩,
  ⟨[], 1, [28, 30], [[27, 28, 30]]⟩,
  ⟨[(0, 4)], 2, [3, 8], [[7, 8, 28], [3, 4, 7]]⟩,
  ⟨[(0, 4)], 1, [24, 26], [[24, 26, 30]]⟩,
  ⟨[], 1, [25, 32], [[25, 26, 32]]⟩,
  ⟨[(0, 5)], 2, [6, 10], [[10, 11, 32], [6, 8, 11]]⟩,
  ⟨[], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[(0, 6)], 2, [12, 15], [[15, 16, 25], [12, 13, 16]]⟩,
  ⟨[(4, 6)], 2, [14, 19], [[14, 15, 18], [18, 19, 24]]⟩,
  ⟨[(2, 6)], 2, [17, 20], [[17, 19, 21], [20, 21, 22]]⟩,
  ⟨[(0, 1), (1, 3), (2, 5)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37449, 17, 545353, 1097, 265, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [], [], [], [17], [], [12], [], [], [], [8], [], [6], [], [], [5, 6], [], [2], [], [], [0], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [2, 3], [4, 5, 6], [4, 5, 6, 7, 8, 9], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [11, 12], [16, 17], [2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17], [7, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0044


open D0044
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step7 : checkChunk gs net (validMask gs) 7 init = true := by decide +kernel
theorem v7 : Verified gs net init 7 (validMask gs) :=
  chunk_verified (n:=7) good perm v0 step7
theorem result : Certified patch 7 := DFlat.Cache.certify LocalDB.valid program_ok routing v7
#print axioms result
end Bench.D0044
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires9 Routes9
namespace Bench.D0046
namespace D0046
noncomputable def patch : Patch := ⟨9, 6, [(0, 1), (0, 8), (0, 14), (1, 2), (1, 11), (1, 14), (2, 3), (2, 11), (2, 12), (3, 4), (3, 12), (4, 5), (4, 10), (4, 12), (5, 6), (5, 9), (5, 10), (6, 7), (6, 9), (7, 8), (7, 9), (7, 13), (8, 13), (8, 14), (9, 10), (9, 13), (10, 12), (10, 13), (11, 12), (11, 13), (11, 14), (12, 13), (13, 14)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 23], [[1, 2, 23]]⟩,
  ⟨[], 1, [22, 32], [[22, 23, 32]]⟩,
  ⟨[(0, 2)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 2, [4, 29], [[4, 5, 30], [29, 30, 32]]⟩,
  ⟨[(2, 3)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(2, 3)], 2, [8, 31], [[7, 8, 28], [28, 29, 31]]⟩,
  ⟨[(3, 4)], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[(3, 5)], 1, [26, 27], [[26, 27, 31]]⟩,
  ⟨[(3, 6)], 2, [9, 12], [[12, 13, 26], [9, 10, 13]]⟩,
  ⟨[(3, 6)], 1, [24, 25], [[24, 25, 27]]⟩,
  ⟨[(3, 7)], 2, [11, 15], [[15, 16, 24], [11, 12, 16]]⟩,
  ⟨[(1, 6), (3, 7)], 2, [19, 20], [[19, 21, 22], [20, 21, 25]]⟩,
  ⟨[(3, 6)], 2, [14, 17], [[17, 18, 20], [14, 15, 18]]⟩,
  ⟨[(1, 2), (2, 4), (3, 5), (5, 6), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[35401, 4681, 17, 265, 2247241, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [], [], [], [16], [], [13], [], [], [10], [], [], [8, 10], [], [], [5], [], [1], [], [0, 1], [], [2], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [4, 5], [0, 1, 3], [7, 8, 10], [0, 1, 3, 4, 5, 6], [11, 13], [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [14, 16], [0, 1, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0046


open D0046
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step7 : checkChunk gs net (validMask gs) 7 init = true := by decide +kernel
theorem v7 : Verified gs net init 7 (validMask gs) :=
  chunk_verified (n:=7) good perm v0 step7
theorem result : Certified patch 7 := DFlat.Cache.certify LocalDB.valid program_ok routing v7
#print axioms result
end Bench.D0046
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires9 Routes9
namespace Bench.D1565
namespace D1565
noncomputable def patch : Patch := ⟨9, 6, [(0, 1), (0, 8), (0, 14), (1, 2), (1, 11), (1, 14), (2, 3), (2, 11), (3, 4), (3, 9), (3, 11), (4, 5), (4, 9), (5, 6), (5, 9), (5, 10), (6, 7), (6, 10), (6, 13), (7, 8), (7, 12), (7, 13), (8, 12), (8, 14), (9, 10), (9, 11), (10, 11), (10, 13), (11, 12), (11, 13), (11, 14), (12, 13), (12, 14)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 23], [[1, 2, 23]]⟩,
  ⟨[], 1, [22, 32], [[22, 23, 32]]⟩,
  ⟨[], 1, [28, 30], [[28, 30, 32]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 30], [0, 2, 5]]⟩,
  ⟨[(1, 3)], 1, [19, 20], [[19, 20, 22]]⟩,
  ⟨[(0, 3)], 2, [21, 29], [[28, 29, 31], [20, 21, 31]]⟩,
  ⟨[(3, 4)], 1, [16, 18], [[16, 18, 21]]⟩,
  ⟨[(3, 4)], 2, [17, 26], [[17, 18, 27], [26, 27, 29]]⟩,
  ⟨[(4, 5)], 1, [13, 15], [[13, 15, 17]]⟩,
  ⟨[(4, 5)], 2, [14, 25], [[14, 15, 24], [24, 25, 26]]⟩,
  ⟨[(5, 6)], 1, [11, 12], [[11, 12, 14]]⟩,
  ⟨[(5, 6)], 2, [8, 10], [[9, 10, 25], [8, 9, 12]]⟩,
  ⟨[(1, 6)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(0, 2), (1, 6), (2, 7), (3, 6), (4, 5)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 35145, 17, 1124681, 272713, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [], [], [], [15], [], [1], [], [], [0, 1], [], [3], [], [3, 4], [], [], [7], [], [], [], [10], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [3, 4, 5], [0, 1, 2], [0, 1, 2, 3, 4, 5, 6], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [14, 15], [10, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1565


open D1565
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step7 : checkChunk gs net (validMask gs) 7 init = true := by decide +kernel
theorem v7 : Verified gs net init 7 (validMask gs) :=
  chunk_verified (n:=7) good perm v0 step7
theorem result : Certified patch 7 := DFlat.Cache.certify LocalDB.valid program_ok routing v7
#print axioms result
end Bench.D1565
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires9 Routes9
namespace Bench.D0006
namespace D0006
noncomputable def patch : Patch := ⟨9, 5, [(0, 1), (0, 8), (0, 13), (1, 2), (1, 12), (1, 13), (2, 3), (2, 12), (3, 4), (3, 9), (3, 12), (4, 5), (4, 9), (5, 6), (5, 9), (5, 10), (6, 7), (6, 10), (7, 8), (7, 10), (7, 11), (8, 11), (8, 13), (9, 10), (9, 11), (9, 12), (10, 11), (11, 12), (11, 13), (12, 13)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 22], [[1, 2, 22]]⟩,
  ⟨[], 1, [21, 28], [[21, 22, 28]]⟩,
  ⟨[(0, 2)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 2, [4, 27], [[27, 28, 29], [4, 5, 29]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 27]]⟩,
  ⟨[(1, 4)], 1, [18, 20], [[18, 20, 21]]⟩,
  ⟨[(3, 4)], 2, [19, 23], [[23, 24, 26], [19, 20, 26]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 23]]⟩,
  ⟨[(4, 5)], 2, [13, 16], [[13, 15, 17], [16, 17, 19]]⟩,
  ⟨[(4, 6)], 1, [11, 12], [[11, 12, 14]]⟩,
  ⟨[(1, 6)], 2, [8, 10], [[9, 10, 25], [8, 9, 12]]⟩,
  ⟨[(2, 6)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(1, 6), (2, 7), (3, 7), (4, 6)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 35145, 1124681, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [], [], [], [14], [], [1], [], [], [0, 1], [], [3], [], [3, 4], [], [], [5], [], [5, 6], [], [10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [3, 4, 7], [3, 4, 5, 6, 7, 8, 9], [0, 1, 2], [5, 6, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14], [13, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0006


open D0006
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step8 : checkChunk gs net (validMask gs) 8 init = true := by decide +kernel
theorem v8 : Verified gs net init 8 (validMask gs) :=
  chunk_verified (n:=8) good perm v0 step8
theorem result : Certified patch 8 := DFlat.Cache.certify LocalDB.valid program_ok routing v8
#print axioms result
end Bench.D0006
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires9 Routes9
namespace Bench.D0005
namespace D0005
noncomputable def patch : Patch := ⟨9, 7, [(0, 1), (0, 8), (0, 13), (1, 2), (1, 13), (1, 14), (2, 3), (2, 14), (3, 4), (3, 9), (3, 11), (3, 14), (4, 5), (4, 10), (4, 11), (5, 6), (5, 10), (6, 7), (6, 10), (6, 12), (7, 8), (7, 9), (7, 12), (7, 15), (8, 13), (8, 15), (9, 11), (9, 12), (9, 14), (9, 15), (10, 11), (10, 12), (11, 12), (13, 14), (13, 15), (14, 15)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 24], [[1, 2, 24]]⟩,
  ⟨[], 1, [25, 34], [[24, 25, 34]]⟩,
  ⟨[(0, 2)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(0, 2)], 2, [5, 35], [[33, 34, 35], [4, 5, 33]]⟩,
  ⟨[(1, 3)], 1, [20, 23], [[20, 23, 25]]⟩,
  ⟨[(1, 3)], 2, [21, 28], [[21, 23, 29], [28, 29, 35]]⟩,
  ⟨[], 1, [9, 11], [[9, 11, 28]]⟩,
  ⟨[(4, 5)], 1, [10, 26], [[9, 10, 26]]⟩,
  ⟨[(3, 5)], 2, [22, 32], [[26, 27, 32], [21, 22, 27]]⟩,
  ⟨[(2, 5), (4, 6)], 2, [3, 6], [[6, 7, 11], [3, 5, 7]]⟩,
  ⟨[(2, 6)], 1, [17, 19], [[17, 19, 22]]⟩,
  ⟨[(4, 6)], 2, [18, 30], [[30, 31, 32], [18, 19, 31]]⟩,
  ⟨[(3, 6)], 2, [8, 13], [[8, 10, 14], [13, 14, 30]]⟩,
  ⟨[(3, 6)], 2, [12, 15], [[12, 13, 16], [15, 16, 18]]⟩,
  ⟨[(1, 5), (4, 6), (5, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 8521, 1097, 561481, 4, 33, 8556873],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [], [], [18], [], [], [8], [], [], [], [7, 8], [], [], [2], [], [0], [], [0, 1], [], [], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11], [6], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [15], [11], [0, 1, 2, 3, 4, 5, 9, 11], [7, 8, 12], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 13], [2, 3], [0, 1, 5], [0, 1, 2, 3, 4, 5], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0005


open D0005
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step9 : checkChunk gs net (validMask gs) 9 init = true := by decide +kernel
theorem v9 : Verified gs net init 9 (validMask gs) :=
  chunk_verified (n:=9) good perm v0 step9
theorem result : Certified patch 9 := DFlat.Cache.certify LocalDB.valid program_ok routing v9
#print axioms result
end Bench.D0005
end
