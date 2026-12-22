import Routes9
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires9 Routes9
namespace Bench.D0055
namespace D0055
noncomputable def patch : Patch := ⟨9, 7, [(0, 1), (0, 8), (0, 11), (1, 2), (1, 11), (1, 14), (2, 3), (2, 13), (2, 14), (3, 4), (3, 12), (3, 13), (4, 5), (4, 12), (5, 6), (5, 10), (5, 12), (6, 7), (6, 10), (7, 8), (7, 9), (7, 10), (8, 9), (8, 11), (9, 10), (9, 11), (9, 12), (9, 15), (10, 12), (11, 14), (11, 15), (12, 13), (12, 15), (13, 14), (13, 15), (14, 15)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 23], [[1, 2, 23]]⟩,
  ⟨[(0, 1)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[], 1, [5, 29], [[4, 5, 29]]⟩,
  ⟨[(0, 3)], 1, [22, 25], [[22, 23, 25]]⟩,
  ⟨[(0, 3)], 2, [27, 35], [[25, 27, 30], [29, 30, 35]]⟩,
  ⟨[(3, 4)], 1, [26, 32], [[26, 27, 32]]⟩,
  ⟨[(3, 4)], 2, [31, 33], [[33, 34, 35], [31, 32, 34]]⟩,
  ⟨[(2, 4)], 2, [3, 7], [[3, 5, 8], [7, 8, 33]]⟩,
  ⟨[(2, 4)], 2, [6, 10], [[6, 7, 11], [10, 11, 31]]⟩,
  ⟨[(3, 5)], 1, [24, 28], [[24, 26, 28]]⟩,
  ⟨[(0, 6)], 2, [19, 21], [[20, 21, 24], [19, 20, 22]]⟩,
  ⟨[(0, 6)], 1, [15, 16], [[15, 16, 28]]⟩,
  ⟨[(0, 7)], 2, [14, 17], [[17, 18, 21], [14, 15, 18]]⟩,
  ⟨[(0, 6), (3, 7)], 2, [9, 12], [[12, 13, 16], [9, 10, 13]]⟩,
  ⟨[(0, 1), (1, 2), (2, 4), (3, 6), (4, 7), (5, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1200713, 37449, 4, 1097, 137, 33, 135418441],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [], [], [19], [], [], [], [10], [], [], [8], [], [1], [], [], [0, 1], [], [3], [], [], [2, 3], [6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [2, 3, 5], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19], [0, 1, 2, 3, 4, 5, 7], [], [0, 1, 4], [18, 19], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19], [8, 9], [0, 1, 2, 3, 4, 5, 7, 14], [10, 11], [0, 1, 2, 3, 4, 5, 7, 8, 9, 13, 14], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0055


open D0055
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step4 : checkChunk gs net (validMask gs) 4 init = true := by decide +kernel
theorem v4 : Verified gs net init 4 (validMask gs) :=
  chunk_verified (n:=4) good perm v0 step4
theorem result : Certified patch 4 := DFlat.Cache.certify LocalDB.valid program_ok routing v4
#print axioms result
end Bench.D0055
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires9 Routes9
namespace Bench.D0053
namespace D0053
noncomputable def patch : Patch := ⟨9, 7, [(0, 1), (0, 8), (0, 11), (1, 2), (1, 9), (1, 11), (2, 3), (2, 9), (3, 4), (3, 9), (3, 12), (4, 5), (4, 12), (5, 6), (5, 10), (5, 12), (6, 7), (6, 10), (7, 8), (7, 10), (7, 13), (7, 14), (8, 11), (8, 13), (9, 11), (9, 12), (9, 15), (10, 12), (10, 14), (11, 13), (11, 15), (12, 14), (12, 15), (13, 14), (13, 15), (14, 15)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [22, 23, 29], [[22, 23, 29]]⟩,
  ⟨[], 1, [30, 34], [[29, 30, 34]]⟩,
  ⟨[], 1, [33, 35], [[33, 34, 35]]⟩,
  ⟨[(1, 4)], 2, [18, 21], [[18, 20, 23], [20, 21, 33]]⟩,
  ⟨[(0, 4)], 1, [2], [[1, 2, 22]]⟩,
  ⟨[(2, 4)], 1, [24, 26], [[24, 26, 30]]⟩,
  ⟨[(2, 5)], 2, [0, 4], [[4, 5, 24], [0, 2, 5]]⟩,
  ⟨[(1, 4), (2, 5)], 2, [25, 31], [[25, 26, 32], [31, 32, 35]]⟩,
  ⟨[(0, 4)], 2, [19, 27], [[19, 21, 28], [27, 28, 31]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 27]]⟩,
  ⟨[(4, 6)], 2, [13, 16], [[13, 14, 17], [16, 17, 19]]⟩,
  ⟨[(4, 6)], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(0, 6)], 2, [8, 9], [[9, 10, 25], [8, 10, 12]]⟩,
  ⟨[(2, 6)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 1), (1, 6), (2, 7), (3, 7), (4, 6)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 18761, 4, 1097, 1124681, 2173257, 67108881],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [], [], [], [13], [], [0], [], [0, 1], [], [], [3], [], [], [3, 4], [], [5], [], [5, 6], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20], [16], [12, 13], [0, 1, 2], [], [3, 4, 7], [5, 6, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19], [12, 13, 14], [3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 10], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0053


open D0053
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
end Bench.D0053
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires9 Routes9
namespace Bench.D0054
namespace D0054
noncomputable def patch : Patch := ⟨9, 7, [(0, 1), (0, 8), (0, 11), (1, 2), (1, 9), (1, 11), (2, 3), (2, 9), (3, 4), (3, 9), (3, 10), (4, 5), (4, 10), (5, 6), (5, 10), (5, 12), (6, 7), (6, 12), (6, 14), (7, 8), (7, 13), (7, 14), (8, 11), (8, 13), (9, 10), (9, 11), (9, 12), (9, 15), (10, 12), (11, 13), (11, 15), (12, 14), (12, 15), (13, 14), (13, 15), (14, 15)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [19, 20, 23], [[19, 20, 23]]⟩,
  ⟨[(1, 2)], 1, [21, 33], [[20, 21, 33]]⟩,
  ⟨[(1, 3)], 1, [22, 29], [[22, 23, 29]]⟩,
  ⟨[(1, 3)], 2, [30, 35], [[29, 30, 34], [33, 34, 35]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 35]]⟩,
  ⟨[(3, 4)], 2, [25, 26], [[26, 27, 32], [25, 27, 30]]⟩,
  ⟨[(1, 5)], 1, [2], [[1, 2, 22]]⟩,
  ⟨[], 2, [0, 4], [[0, 2, 5], [4, 5, 25]]⟩,
  ⟨[(2, 4), (3, 5)], 2, [16, 17], [[17, 18, 31], [16, 18, 21]]⟩,
  ⟨[(1, 5)], 1, [24, 28], [[24, 26, 28]]⟩,
  ⟨[(1, 5)], 2, [13, 14], [[13, 15, 17], [14, 15, 28]]⟩,
  ⟨[(1, 6)], 1, [9, 10], [[9, 10, 24]]⟩,
  ⟨[(1, 6)], 2, [8, 11], [[8, 10, 12], [11, 12, 14]]⟩,
  ⟨[(1, 6), (3, 7)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 2), (1, 6), (2, 7), (3, 6), (4, 6)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 1097, 4, 35145, 1124681, 272713, 134217745],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [], [], [], [10], [], [0], [], [0, 1], [], [], [2], [], [2, 3], [], [], [5], [], [], [], [9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20], [20], [0, 1, 4], [10, 11], [0, 1, 2, 3, 4, 6, 7], [], [2, 3, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19], [10, 11, 14], [5, 8], [0, 1, 2, 3, 4, 6, 7, 13], [9, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 15, 17, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0054


open D0054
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
end Bench.D0054
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires9 Routes9
namespace Bench.D0008
namespace D0008
noncomputable def patch : Patch := ⟨9, 6, [(0, 1), (0, 8), (0, 14), (1, 2), (1, 9), (1, 14), (2, 3), (2, 9), (2, 10), (3, 4), (3, 10), (4, 5), (4, 10), (4, 12), (5, 6), (5, 12), (6, 7), (6, 11), (6, 12), (6, 13), (7, 8), (7, 11), (8, 11), (8, 14), (9, 10), (9, 11), (9, 13), (9, 14), (10, 12), (10, 13), (11, 13), (11, 14), (12, 13)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [25, 26, 30], [[25, 26, 30]]⟩,
  ⟨[(0, 2)], 1, [27, 31], [[25, 27, 31]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 31]]⟩,
  ⟨[(3, 4)], 1, [20, 21], [[20, 21, 22]]⟩,
  ⟨[(0, 4)], 2, [16, 19], [[17, 19, 30], [16, 17, 21]]⟩,
  ⟨[(3, 5)], 1, [2], [[1, 2, 23]]⟩,
  ⟨[(2, 4)], 2, [0, 4], [[4, 5, 27], [0, 2, 5]]⟩,
  ⟨[], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(1, 5)], 2, [8, 29], [[7, 8, 24], [24, 26, 29]]⟩,
  ⟨[(3, 5)], 2, [18, 28], [[18, 19, 32], [28, 29, 32]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 28]]⟩,
  ⟨[(5, 6)], 2, [11, 14], [[14, 15, 18], [11, 13, 15]]⟩,
  ⟨[(3, 6), (5, 7)], 2, [6, 9], [[6, 8, 10], [9, 10, 12]]⟩,
  ⟨[(0, 4), (2, 6), (3, 7), (4, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 265, 150089, 8777, 543305, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [], [], [], [11], [], [9], [], [], [0], [], [0, 1], [], [], [3], [], [], [2, 3], [], [], [14], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18], [7, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 17, 18], [2, 3, 5]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0008


open D0008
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
end Bench.D0008
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires9 Routes9
namespace Bench.D0009
namespace D0009
noncomputable def patch : Patch := ⟨9, 6, [(0, 1), (0, 8), (0, 14), (1, 2), (1, 13), (1, 14), (2, 3), (2, 13), (3, 4), (3, 11), (3, 13), (4, 5), (4, 10), (4, 11), (5, 6), (5, 10), (6, 7), (6, 9), (6, 10), (7, 8), (7, 9), (8, 9), (8, 12), (8, 14), (9, 10), (9, 12), (10, 11), (10, 12), (11, 12), (11, 13), (12, 13), (12, 14), (13, 14)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [21, 22, 25], [[21, 22, 25]]⟩,
  ⟨[], 1, [24, 27], [[24, 25, 27]]⟩,
  ⟨[], 1, [26, 28], [[26, 27, 28]]⟩,
  ⟨[], 1, [29, 30], [[28, 29, 30]]⟩,
  ⟨[(1, 4)], 2, [23, 32], [[22, 23, 31], [30, 31, 32]]⟩,
  ⟨[(4, 5)], 1, [2], [[1, 2, 23]]⟩,
  ⟨[], 2, [0, 4], [[0, 2, 5], [4, 5, 32]]⟩,
  ⟨[(3, 5)], 1, [12, 13], [[12, 13, 26]]⟩,
  ⟨[(1, 5)], 2, [8, 10], [[9, 10, 29], [8, 9, 13]]⟩,
  ⟨[(3, 5)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(2, 6)], 1, [17, 18], [[17, 18, 24]]⟩,
  ⟨[(1, 6)], 2, [11, 14], [[14, 15, 18], [11, 12, 15]]⟩,
  ⟨[(0, 6), (1, 7)], 2, [16, 19], [[16, 17, 20], [19, 20, 21]]⟩,
  ⟨[(0, 4), (1, 5)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[149833, 4425, 585, 4802889, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [], [], [], [10], [], [6], [], [], [5, 6], [], [], [8], [], [3], [], [], [2, 3], [], [0], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18], [2, 3, 4], [0, 1, 18], [8, 9], [0, 1, 2, 3, 4, 17, 18], [0, 1, 2, 3, 4, 8, 9, 16, 17, 18], [5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18], [10, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0009


open D0009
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
end Bench.D0009
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires9 Routes9
namespace Bench.D0014
namespace D0014
noncomputable def patch : Patch := ⟨9, 6, [(0, 1), (0, 8), (0, 12), (1, 2), (1, 11), (1, 12), (2, 3), (2, 11), (2, 13), (3, 4), (3, 13), (4, 5), (4, 10), (4, 13), (5, 6), (5, 10), (6, 7), (6, 9), (6, 10), (7, 8), (7, 9), (8, 9), (8, 12), (9, 10), (9, 12), (9, 14), (10, 13), (10, 14), (11, 12), (11, 13), (11, 14), (12, 14), (13, 14)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 22], [[1, 2, 22]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 1, [21, 24], [[21, 22, 24]]⟩,
  ⟨[(0, 3)], 1, [4, 28], [[4, 5, 28]]⟩,
  ⟨[(0, 3)], 2, [25, 30], [[24, 25, 31], [28, 30, 31]]⟩,
  ⟨[(0, 4)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(0, 4)], 2, [8, 32], [[29, 30, 32], [7, 8, 29]]⟩,
  ⟨[(3, 4)], 2, [23, 26], [[26, 27, 32], [23, 25, 27]]⟩,
  ⟨[(2, 5)], 1, [19, 20], [[19, 20, 21]]⟩,
  ⟨[(4, 5)], 2, [16, 18], [[16, 17, 20], [17, 18, 23]]⟩,
  ⟨[(2, 6)], 1, [12, 13], [[12, 13, 26]]⟩,
  ⟨[(3, 6)], 2, [6, 9], [[9, 10, 13], [6, 8, 10]]⟩,
  ⟨[(2, 6), (3, 7)], 2, [11, 14], [[11, 12, 15], [14, 15, 18]]⟩,
  ⟨[(0, 1), (4, 6), (5, 7), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[150089, 4681, 17, 4, 265, 33704521],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [], [], [], [17], [], [12], [], [], [3], [], [], [2, 3], [], [0], [], [], [0, 1], [], [5], [5, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [0, 1, 6], [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17], [], [2, 3, 4], [0, 1, 6, 9], [15, 17], [11, 12], [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 14, 15, 17], [0, 1, 2, 3, 4, 6, 8, 9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0014


open D0014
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
end Bench.D0014
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires9 Routes9
namespace Bench.D0042
namespace D0042
noncomputable def patch : Patch := ⟨9, 6, [(0, 1), (0, 8), (0, 13), (1, 2), (1, 11), (1, 13), (2, 3), (2, 10), (2, 11), (3, 4), (3, 10), (4, 5), (4, 9), (4, 10), (5, 6), (5, 9), (6, 7), (6, 9), (6, 12), (7, 8), (7, 12), (8, 12), (8, 13), (8, 14), (9, 10), (9, 11), (9, 12), (9, 14), (10, 11), (11, 13), (11, 14), (12, 14), (13, 14)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 22], [[1, 2, 22]]⟩,
  ⟨[], 1, [23, 32], [[22, 23, 32]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 32]]⟩,
  ⟨[(0, 3)], 2, [0, 4], [[4, 5, 29], [0, 2, 5]]⟩,
  ⟨[(0, 3)], 1, [25, 27], [[25, 27, 30]]⟩,
  ⟨[(1, 3)], 2, [21, 26], [[26, 27, 31], [21, 23, 31]]⟩,
  ⟨[(1, 4)], 1, [24, 28], [[24, 25, 28]]⟩,
  ⟨[(0, 4)], 2, [3, 7], [[7, 8, 28], [3, 4, 8]]⟩,
  ⟨[(3, 5)], 1, [19, 20], [[19, 20, 21]]⟩,
  ⟨[(1, 5)], 2, [16, 17], [[16, 18, 20], [17, 18, 26]]⟩,
  ⟨[(3, 6)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(0, 6)], 2, [9, 12], [[12, 13, 24], [9, 10, 13]]⟩,
  ⟨[(3, 6)], 2, [11, 14], [[11, 12, 15], [14, 15, 17]]⟩,
  ⟨[(0, 2), (1, 4), (4, 6), (5, 7), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 137, 17, 281161, 4, 8997449],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [], [], [], [15], [], [], [9], [], [4], [], [], [3, 4], [], [0], [], [0, 1], [], [], [5], [5, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [], [2, 3, 4], [2, 3, 4, 8, 9, 10], [0, 1, 6], [0, 1, 5, 6, 7, 11, 12], [8, 9], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [5, 7, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0042


open D0042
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
end Bench.D0042
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires9 Routes9
namespace Bench.D0043
namespace D0043
noncomputable def patch : Patch := ⟨9, 6, [(0, 1), (0, 8), (0, 14), (1, 2), (1, 9), (1, 11), (1, 14), (2, 3), (2, 9), (2, 10), (3, 4), (3, 10), (4, 5), (4, 10), (4, 13), (5, 6), (5, 13), (6, 7), (6, 12), (6, 13), (7, 8), (7, 12), (8, 12), (8, 14), (9, 10), (9, 11), (9, 13), (10, 13), (11, 12), (11, 13), (11, 14), (12, 13), (12, 14)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 23], [[1, 2, 23]]⟩,
  ⟨[(0, 1)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[], 1, [5, 30], [[5, 6, 30]]⟩,
  ⟨[(0, 2)], 2, [22, 28], [[22, 23, 32], [28, 30, 32]]⟩,
  ⟨[(0, 3)], 1, [4, 25], [[4, 5, 25]]⟩,
  ⟨[(0, 3)], 2, [26, 31], [[25, 26, 29], [28, 29, 31]]⟩,
  ⟨[(3, 4)], 1, [24, 27], [[24, 26, 27]]⟩,
  ⟨[(0, 5)], 2, [3, 9], [[8, 9, 24], [3, 4, 8]]⟩,
  ⟨[(0, 5)], 1, [13, 14], [[13, 14, 27]]⟩,
  ⟨[(0, 6)], 2, [7, 10], [[7, 9, 11], [10, 11, 13]]⟩,
  ⟨[(0, 6)], 1, [12, 16], [[12, 14, 16]]⟩,
  ⟨[(3, 6)], 2, [15, 18], [[15, 16, 19], [18, 19, 31]]⟩,
  ⟨[(2, 6)], 2, [17, 20], [[17, 18, 21], [20, 21, 22]]⟩,
  ⟨[(0, 1), (1, 4), (2, 5), (3, 4)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 521, 33, 300169, 17545, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [], [], [], [], [17], [], [9], [], [], [5], [], [5, 6], [], [], [4], [], [], [2, 4], [], [0], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [8, 9], [13], [5, 6, 7, 8, 9, 10], [5, 6, 7], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [5, 6, 7, 8, 9, 10, 11, 13], [16, 17], [2, 3, 4], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0043


open D0043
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
end Bench.D0043
end
