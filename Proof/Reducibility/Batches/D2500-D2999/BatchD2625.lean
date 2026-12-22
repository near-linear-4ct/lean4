import Routes10
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D2625
namespace D2625
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 16), (1, 2), (1, 14), (1, 16), (2, 3), (2, 14), (3, 4), (3, 14), (3, 15), (4, 5), (4, 10), (4, 15), (5, 6), (5, 10), (5, 12), (6, 7), (6, 12), (6, 13), (7, 8), (7, 11), (7, 13), (8, 9), (8, 11), (9, 11), (9, 16), (10, 12), (10, 15), (10, 16), (11, 13), (11, 16), (12, 13), (12, 16), (13, 16), (14, 15), (14, 16), (15, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [9, 10, 35], [[9, 10, 35]]⟩,
  ⟨[(0, 2)], 1, [6, 7], [[6, 7, 9]]⟩,
  ⟨[], 1, [3, 4], [[3, 4, 7]]⟩,
  ⟨[(0, 3)], 2, [5, 37], [[35, 36, 37], [4, 5, 36]]⟩,
  ⟨[(1, 4)], 1, [8, 13], [[8, 10, 13]]⟩,
  ⟨[(1, 4)], 2, [12, 29], [[12, 13, 28], [28, 29, 37]]⟩,
  ⟨[], 1, [27, 33], [[27, 29, 33]]⟩,
  ⟨[(4, 6)], 2, [11, 16], [[15, 16, 27], [11, 12, 15]]⟩,
  ⟨[(3, 6)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [26], [[1, 2, 26]]⟩,
  ⟨[(4, 7)], 1, [32, 34], [[32, 33, 34]]⟩,
  ⟨[(4, 7)], 2, [25, 30], [[30, 31, 34], [25, 26, 31]]⟩,
  ⟨[(3, 7), (4, 8)], 2, [14, 19], [[18, 19, 32], [14, 16, 18]]⟩,
  ⟨[(4, 7)], 2, [17, 21], [[21, 22, 30], [17, 19, 22]]⟩,
  ⟨[(3, 7)], 2, [20, 23], [[23, 24, 25], [20, 21, 24]]⟩,
  ⟨[(0, 6), (1, 6), (3, 6), (4, 5)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4425, 2246985, 67913, 543049, 17, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [], [10], [], [19], [], [19, 20], [], [], [], [16], [], [12], [], [], [5], [], [], [], [3], [], [1], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [11, 12], [14, 16], [10, 14, 15, 16, 17, 18, 19, 20, 21], [2, 3], [2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [4, 5], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [4, 5, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [19, 20, 21], [10, 18], [10, 17, 18, 19, 20, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2625


open D2625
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
end Bench.D2625
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0015
namespace D0015
noncomputable def patch : Patch := ⟨10, 6, [(0, 1), (0, 9), (0, 15), (1, 2), (1, 10), (1, 15), (2, 3), (2, 10), (2, 14), (3, 4), (3, 14), (4, 5), (4, 13), (4, 14), (5, 6), (5, 13), (6, 7), (6, 11), (6, 13), (7, 8), (7, 11), (7, 12), (8, 9), (8, 12), (9, 12), (9, 15), (10, 11), (10, 12), (10, 14), (10, 15), (11, 12), (11, 13), (11, 14), (12, 15), (13, 14)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 4, 7], [[3, 4, 7]]⟩,
  ⟨[(1, 2)], 1, [5, 29], [[4, 5, 29]]⟩,
  ⟨[(1, 3)], 1, [8, 28], [[7, 8, 28]]⟩,
  ⟨[(1, 4)], 1, [27, 33], [[27, 29, 33]]⟩,
  ⟨[(1, 5)], 2, [30, 32], [[26, 27, 30], [26, 28, 32]]⟩,
  ⟨[(2, 5)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [25], [[1, 2, 25]]⟩,
  ⟨[(1, 5)], 2, [24], [[24, 25, 33]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 24]]⟩,
  ⟨[(4, 5)], 2, [19, 20], [[19, 21, 23], [20, 21, 30]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 20]]⟩,
  ⟨[(2, 6)], 2, [18, 34], [[31, 32, 34], [17, 18, 31]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 34]]⟩,
  ⟨[(6, 8)], 2, [11, 14], [[11, 12, 15], [14, 15, 18]]⟩,
  ⟨[(3, 7), (6, 8)], 2, [6, 9], [[6, 8, 10], [9, 10, 13]]⟩,
  ⟨[(0, 1), (2, 7), (3, 8), (4, 8), (5, 6), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 150089, 2181705, 4681, 265, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [], [], [], [13], [], [19], [], [], [0], [], [], [0, 1], [], [2], [], [], [2, 3], [], [7], [], [], [8], [8, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 15, 17, 19], [0, 1, 2, 3, 4, 5, 6, 7, 9, 14, 15, 17, 19], [17, 19], [13, 18], [7, 9], [2, 3, 6], [0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 9, 13, 14, 15, 16, 17, 18, 19], [0, 1, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0015


open D0015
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
end Bench.D0015
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0016
namespace D0016
noncomputable def patch : Patch := ⟨10, 6, [(0, 1), (0, 9), (0, 15), (1, 2), (1, 13), (1, 15), (2, 3), (2, 13), (3, 4), (3, 13), (3, 14), (4, 5), (4, 14), (5, 6), (5, 10), (5, 12), (5, 14), (6, 7), (6, 10), (7, 8), (7, 10), (7, 11), (8, 9), (8, 11), (9, 11), (9, 15), (10, 11), (10, 12), (11, 12), (11, 15), (12, 13), (12, 14), (12, 15), (13, 14), (13, 15)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 25], [[1, 2, 25]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 1, [24, 29], [[24, 25, 29]]⟩,
  ⟨[(0, 3)], 1, [4, 34], [[4, 5, 34]]⟩,
  ⟨[(0, 3)], 2, [28, 30], [[30, 32, 34], [28, 29, 32]]⟩,
  ⟨[(3, 4)], 1, [26, 27], [[26, 27, 28]]⟩,
  ⟨[(4, 5)], 1, [20, 21], [[20, 21, 26]]⟩,
  ⟨[(2, 5)], 2, [19, 22], [[22, 23, 24], [19, 21, 23]]⟩,
  ⟨[(2, 6)], 1, [17, 18], [[17, 18, 20]]⟩,
  ⟨[(4, 6)], 2, [13, 15], [[13, 14, 18], [14, 15, 27]]⟩,
  ⟨[(3, 6)], 2, [16, 33], [[15, 16, 31], [30, 31, 33]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 33]]⟩,
  ⟨[(0, 8)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 7), (6, 8)], 2, [8, 11], [[8, 10, 12], [11, 12, 16]]⟩,
  ⟨[(0, 1), (2, 6), (3, 7), (4, 8), (5, 7), (6, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 2238793, 35145, 17, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [], [], [], [18], [], [2], [], [2, 3], [], [], [0], [], [], [], [0, 1], [], [7], [], [7, 9], [], [], [11], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [7, 9, 12], [8], [7, 8, 9, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 18], [0, 1, 2, 3, 4, 5, 6], [0, 1, 5], [0, 1, 2, 3, 4, 5, 6, 14, 16, 18], [2, 3, 4], [16, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0016


open D0016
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
end Bench.D0016
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0047
namespace D0047
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 16), (1, 2), (1, 14), (1, 15), (1, 16), (2, 3), (2, 14), (3, 4), (3, 13), (3, 14), (4, 5), (4, 13), (5, 6), (5, 11), (5, 13), (6, 7), (6, 10), (6, 11), (6, 15), (7, 8), (7, 10), (8, 9), (8, 10), (8, 12), (9, 12), (9, 16), (10, 12), (10, 15), (11, 13), (11, 14), (11, 15), (12, 15), (12, 16), (13, 14), (14, 15), (15, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 27], [[1, 2, 27]]⟩,
  ⟨[], 1, [26, 34], [[26, 27, 34]]⟩,
  ⟨[], 1, [33, 37], [[33, 34, 37]]⟩,
  ⟨[(0, 2)], 2, [0, 5], [[0, 2, 6], [5, 6, 37]]⟩,
  ⟨[(1, 3)], 1, [23, 25], [[23, 25, 26]]⟩,
  ⟨[(0, 3)], 2, [24, 29], [[24, 25, 28], [28, 29, 33]]⟩,
  ⟨[], 1, [18, 20], [[18, 20, 29]]⟩,
  ⟨[(3, 5)], 2, [17, 21], [[17, 18, 22], [21, 22, 24]]⟩,
  ⟨[(3, 5)], 1, [19, 32], [[19, 20, 32]]⟩,
  ⟨[(1, 5)], 2, [4, 31], [[31, 32, 36], [4, 5, 36]]⟩,
  ⟨[], 1, [30, 35], [[30, 31, 35]]⟩,
  ⟨[(1, 7)], 2, [14, 16], [[15, 16, 30], [14, 15, 19]]⟩,
  ⟨[(1, 7)], 1, [10, 11], [[10, 11, 35]]⟩,
  ⟨[(5, 7)], 2, [3, 7], [[7, 8, 11], [3, 4, 8]]⟩,
  ⟨[(1, 7), (5, 8)], 2, [9, 12], [[9, 10, 13], [12, 13, 16]]⟩,
  ⟨[(0, 2), (2, 5), (3, 7), (4, 8), (5, 6), (6, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[283273, 37513, 35803785, 1161, 17, 33, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [], [], [17], [], [3], [], [], [2, 3], [], [0], [], [], [0, 1], [], [], [6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [], [11], [], [11, 12], [], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [11, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13], [0, 1, 5], [0, 1, 2, 3, 4, 5, 7], [0, 1, 2, 3, 4, 5, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19], [2, 3, 4], [9], [17, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0047


open D0047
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
end Bench.D0047
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0048
namespace D0048
noncomputable def patch : Patch := ⟨10, 8, [(0, 1), (0, 9), (0, 12), (1, 2), (1, 12), (1, 14), (1, 17), (2, 3), (2, 13), (2, 17), (3, 4), (3, 13), (4, 5), (4, 13), (4, 16), (5, 6), (5, 10), (5, 14), (5, 16), (6, 7), (6, 10), (7, 8), (7, 10), (7, 11), (7, 15), (8, 9), (8, 15), (9, 12), (9, 15), (10, 11), (10, 14), (11, 12), (11, 14), (11, 15), (12, 14), (12, 15), (13, 16), (13, 17), (14, 16), (14, 17), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 27], [[1, 2, 27]]⟩,
  ⟨[], 1, [28, 35], [[27, 28, 35]]⟩,
  ⟨[(0, 2)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[], 1, [5, 34], [[4, 5, 34]]⟩,
  ⟨[(0, 3)], 2, [32, 33], [[31, 33, 35], [31, 32, 34]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 33]]⟩,
  ⟨[(1, 4)], 2, [21, 25], [[25, 26, 28], [21, 24, 26]]⟩,
  ⟨[(1, 4), (3, 5)], 2, [22, 30], [[22, 23, 29], [29, 30, 32]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 30]]⟩,
  ⟨[], 1, [18, 38], [[17, 18, 38]]⟩,
  ⟨[(0, 6)], 2, [6, 40], [[38, 39, 40], [5, 6, 39]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 40]]⟩,
  ⟨[(6, 7)], 2, [3, 8], [[8, 9, 37], [3, 6, 9]]⟩,
  ⟨[(4, 7), (5, 8)], 2, [15, 19], [[19, 20, 22], [15, 16, 20]]⟩,
  ⟨[(0, 7), (6, 8)], 2, [12, 13], [[13, 14, 36], [12, 14, 18]]⟩,
  ⟨[(5, 7)], 2, [7, 10], [[7, 8, 11], [10, 11, 13]]⟩,
  ⟨[(0, 2), (1, 4), (2, 7), (3, 8), (4, 5), (5, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[70793, 8950921, 4, 265, 33, 17339529, 17545, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [], [], [21], [], [], [], [], [7], [], [0], [], [0, 1], [], [], [], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11], [3], [], [5], [], [4, 5], [], [], [], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [15, 16], [4, 5, 13], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [17], [20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21], [0, 1, 2], [6, 7], [0, 1, 2, 6, 7, 8, 9, 10], [10], [0, 1, 2, 6, 7, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0048


open D0048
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
end Bench.D0048
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0051
namespace D0051
noncomputable def patch : Patch := ⟨10, 6, [(0, 1), (0, 9), (0, 14), (1, 2), (1, 14), (1, 15), (2, 3), (2, 13), (2, 15), (3, 4), (3, 13), (4, 5), (4, 11), (4, 13), (5, 6), (5, 11), (6, 7), (6, 10), (6, 11), (7, 8), (7, 10), (8, 9), (8, 10), (8, 12), (9, 12), (9, 14), (10, 11), (10, 12), (11, 12), (11, 13), (12, 13), (12, 14), (12, 15), (13, 15), (14, 15)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [7, 8, 33], [[7, 8, 33]]⟩,
  ⟨[(1, 2)], 1, [3, 5], [[3, 5, 8]]⟩,
  ⟨[(1, 3)], 1, [30, 32], [[30, 32, 33]]⟩,
  ⟨[(1, 3)], 2, [4, 31], [[31, 32, 34], [4, 5, 34]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 31]]⟩,
  ⟨[], 1, [2], [[1, 2, 25]]⟩,
  ⟨[(3, 4)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(0, 4)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(1, 5)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[(1, 5)], 2, [9, 12], [[12, 13, 29], [9, 10, 13]]⟩,
  ⟨[(3, 6)], 1, [21, 23], [[21, 23, 24]]⟩,
  ⟨[(1, 6)], 2, [22, 26], [[26, 27, 28], [22, 23, 27]]⟩,
  ⟨[(3, 7)], 1, [11, 15], [[11, 12, 15]]⟩,
  ⟨[(3, 7)], 2, [14, 17], [[14, 15, 18], [17, 18, 26]]⟩,
  ⟨[(6, 7)], 2, [16, 19], [[19, 20, 22], [16, 17, 20]]⟩,
  ⟨[(1, 2), (2, 4), (3, 5), (4, 5), (5, 6), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[150089, 4681, 8997449, 137, 4, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [], [], [12], [], [], [], [18], [], [11], [], [], [9, 11], [], [4], [], [], [2, 4], [], [1], [], [0, 1], [], [7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19], [2, 3, 4], [0, 1, 6], [0, 1, 2, 3, 4, 5, 6], [8, 9, 11], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 17, 18, 19], [18, 19], [12, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0051


open D0051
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
end Bench.D0051
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D1566
namespace D1566
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 16), (1, 2), (1, 12), (1, 13), (1, 16), (2, 3), (2, 13), (3, 4), (3, 11), (3, 13), (4, 5), (4, 10), (4, 11), (5, 6), (5, 10), (6, 7), (6, 10), (6, 12), (6, 15), (7, 8), (7, 15), (8, 9), (8, 14), (8, 15), (9, 14), (9, 16), (10, 11), (10, 12), (11, 12), (11, 13), (12, 13), (12, 14), (12, 15), (12, 16), (14, 15), (14, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 27], [[1, 2, 27]]⟩,
  ⟨[], 1, [26, 37], [[26, 27, 37]]⟩,
  ⟨[], 1, [33, 35], [[33, 35, 37]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[0, 2, 6], [4, 6, 35]]⟩,
  ⟨[(1, 3)], 1, [23, 24], [[23, 24, 26]]⟩,
  ⟨[(0, 3)], 2, [25, 34], [[24, 25, 36], [33, 34, 36]]⟩,
  ⟨[], 1, [19, 20], [[19, 20, 34]]⟩,
  ⟨[(3, 4)], 2, [17, 21], [[17, 20, 22], [21, 22, 25]]⟩,
  ⟨[(3, 5)], 1, [18, 29], [[18, 19, 29]]⟩,
  ⟨[], 1, [28, 30], [[28, 29, 30]]⟩,
  ⟨[(1, 6)], 2, [5, 31], [[30, 31, 32], [4, 5, 32]]⟩,
  ⟨[(1, 7)], 1, [13, 14], [[13, 14, 28]]⟩,
  ⟨[(1, 7)], 2, [9, 11], [[9, 10, 14], [10, 11, 31]]⟩,
  ⟨[(6, 7)], 2, [3, 7], [[7, 8, 11], [3, 5, 8]]⟩,
  ⟨[(1, 7), (5, 8)], 2, [12, 15], [[15, 16, 18], [12, 13, 16]]⟩,
  ⟨[(0, 2), (2, 5), (3, 6), (4, 7), (5, 8), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[8841, 1161, 17, 33, 19042953, 1086089, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [], [], [17], [], [3], [], [], [2, 3], [], [], [4], [], [1], [], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [], [], [11], [], [], [11, 12], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [4, 6], [2, 3, 4, 5, 6, 7, 8, 9], [2, 3, 5, 7, 8], [2, 3, 5], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13], [17, 18], [11, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1566


open D1566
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
end Bench.D1566
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D1571
namespace D1571
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 16), (1, 2), (1, 10), (1, 16), (2, 3), (2, 10), (3, 4), (3, 10), (3, 14), (4, 5), (4, 14), (4, 15), (5, 6), (5, 15), (6, 7), (6, 12), (6, 13), (6, 15), (7, 8), (7, 12), (8, 9), (8, 11), (8, 12), (9, 11), (9, 16), (10, 11), (10, 12), (10, 13), (10, 14), (10, 16), (11, 12), (11, 16), (12, 13), (13, 14), (13, 15), (14, 15)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [22, 23, 25], [[22, 23, 25]]⟩,
  ⟨[], 1, [26, 33], [[25, 26, 33]]⟩,
  ⟨[], 1, [27, 31], [[27, 31, 33]]⟩,
  ⟨[(1, 4)], 2, [24, 28], [[23, 24, 32], [27, 28, 32]]⟩,
  ⟨[(2, 4)], 1, [2], [[1, 2, 26]]⟩,
  ⟨[(1, 3)], 2, [0, 4], [[0, 2, 5], [4, 5, 31]]⟩,
  ⟨[(1, 4)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 21]]⟩,
  ⟨[(2, 5)], 2, [18, 29], [[17, 18, 34], [28, 29, 34]]⟩,
  ⟨[(5, 6)], 1, [19, 36], [[18, 19, 36]]⟩,
  ⟨[(5, 6)], 2, [30, 37], [[35, 36, 37], [29, 30, 35]]⟩,
  ⟨[(1, 7)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(6, 7)], 2, [6, 10], [[6, 7, 9], [9, 10, 30]]⟩,
  ⟨[(1, 7)], 2, [8, 13], [[8, 10, 12], [12, 13, 37]]⟩,
  ⟨[(5, 7)], 2, [11, 14], [[11, 13, 15], [14, 15, 19]]⟩,
  ⟨[(0, 3), (1, 6), (2, 6), (3, 5), (4, 7), (5, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 9521481, 149833, 280905, 1097, 8521, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [], [14], [], [6], [], [4, 6], [], [], [2], [], [], [0], [], [], [], [0, 1], [], [12], [], [], [12, 13], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [4, 5, 6], [14, 15], [12, 13, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19], [10], [0, 1, 2, 3, 7, 9], [0, 1, 9], [2, 3]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1571


open D1571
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
end Bench.D1571
end
