import Routes10
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0087
namespace D0087
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 13), (1, 2), (1, 13), (1, 15), (2, 3), (2, 14), (2, 15), (3, 4), (3, 14), (4, 5), (4, 12), (4, 14), (5, 6), (5, 12), (6, 7), (6, 10), (6, 12), (7, 8), (7, 10), (8, 9), (8, 10), (8, 11), (9, 11), (9, 13), (10, 11), (10, 12), (11, 12), (11, 13), (11, 16), (12, 14), (12, 16), (13, 15), (13, 16), (14, 15), (14, 16), (15, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 25], [[1, 2, 25]]⟩,
  ⟨[], 1, [24, 29], [[24, 25, 29]]⟩,
  ⟨[], 1, [30, 34], [[29, 30, 34]]⟩,
  ⟨[(0, 3)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(0, 3)], 2, [5, 37], [[33, 34, 37], [4, 5, 33]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 37]]⟩,
  ⟨[(3, 5)], 2, [3, 7], [[3, 5, 8], [7, 8, 35]]⟩,
  ⟨[(2, 4), (3, 5)], 2, [28, 31], [[28, 30, 32], [31, 32, 36]]⟩,
  ⟨[(3, 5)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(3, 5)], 2, [9, 12], [[9, 10, 13], [12, 13, 31]]⟩,
  ⟨[(1, 6)], 1, [21, 23], [[21, 23, 24]]⟩,
  ⟨[(4, 6)], 2, [22, 27], [[26, 27, 28], [22, 23, 26]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 27]]⟩,
  ⟨[(1, 7)], 2, [11, 14], [[14, 15, 18], [11, 12, 15]]⟩,
  ⟨[(1, 7), (6, 8)], 2, [16, 19], [[19, 20, 22], [16, 17, 20]]⟩,
  ⟨[(1, 2), (2, 3), (3, 5), (4, 5), (5, 6), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[150089, 8997449, 4681, 4, 137, 33, 1082739273],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [18], [], [], [], [13], [], [10], [], [], [8, 10], [], [3], [], [], [2, 3], [], [1], [], [0, 1], [], [7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [0, 1, 6], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [], [8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 11], [17, 18], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [13, 14], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0087


open D0087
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
end Bench.D0087
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0088
namespace D0088
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 13), (1, 2), (1, 13), (1, 15), (2, 3), (2, 14), (2, 15), (3, 4), (3, 14), (4, 5), (4, 11), (4, 14), (5, 6), (5, 11), (6, 7), (6, 10), (6, 11), (7, 8), (7, 10), (7, 12), (8, 9), (8, 12), (9, 12), (9, 13), (10, 11), (10, 12), (10, 14), (10, 16), (11, 14), (12, 13), (12, 16), (13, 15), (13, 16), (14, 15), (14, 16), (15, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 25], [[1, 2, 25]]⟩,
  ⟨[(0, 1)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(0, 2)], 1, [24, 31], [[24, 25, 31]]⟩,
  ⟨[], 1, [32, 34], [[31, 32, 34]]⟩,
  ⟨[(0, 3)], 2, [5, 37], [[33, 34, 37], [4, 5, 33]]⟩,
  ⟨[(0, 4)], 1, [27, 29], [[27, 29, 32]]⟩,
  ⟨[(0, 4)], 2, [28, 35], [[35, 36, 37], [28, 29, 36]]⟩,
  ⟨[(3, 4)], 2, [3, 7], [[3, 5, 8], [7, 8, 35]]⟩,
  ⟨[(0, 5)], 1, [20, 21], [[20, 21, 27]]⟩,
  ⟨[(2, 5)], 2, [19, 22], [[19, 21, 23], [22, 23, 24]]⟩,
  ⟨[(3, 6)], 1, [26, 30], [[26, 28, 30]]⟩,
  ⟨[(2, 7)], 2, [16, 18], [[16, 17, 20], [17, 18, 26]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 18]]⟩,
  ⟨[(2, 7)], 2, [11, 13], [[12, 13, 30], [11, 12, 15]]⟩,
  ⟨[(0, 7)], 2, [6, 9], [[9, 10, 13], [6, 7, 10]]⟩,
  ⟨[(0, 1), (1, 4), (2, 7), (3, 8), (5, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[150089, 4681, 2181705, 4, 137, 33, 537021001],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [20], [], [], [], [11], [], [1], [], [], [0, 1], [], [3], [], [], [3, 4], [], [5], [], [], [8], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [3, 4, 6], [5, 10], [0, 1, 2, 3, 4, 6, 7], [], [0, 1, 2], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20], [5, 10, 15], [17, 20], [0, 1, 2, 3, 4, 6, 7, 11, 12, 13, 14, 16, 17, 20], [11, 12], [0, 1, 2, 3, 4, 6, 7, 14], [0, 1, 2, 3, 4, 6, 7, 11, 12, 13, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0088


open D0088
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
end Bench.D0088
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0272
namespace D0272
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 12), (1, 2), (1, 11), (1, 12), (2, 3), (2, 11), (3, 4), (3, 11), (3, 14), (4, 5), (4, 14), (5, 6), (5, 14), (5, 15), (6, 7), (6, 13), (6, 15), (6, 16), (7, 8), (7, 10), (7, 13), (8, 9), (8, 10), (9, 10), (9, 12), (10, 12), (10, 13), (11, 12), (11, 14), (11, 15), (11, 16), (12, 13), (12, 16), (13, 16), (14, 15), (15, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [18, 19, 37], [[18, 19, 37]]⟩,
  ⟨[(1, 2)], 1, [17, 35], [[17, 19, 35]]⟩,
  ⟨[(1, 3)], 1, [31, 32], [[31, 32, 37]]⟩,
  ⟨[(1, 3)], 2, [29, 33], [[33, 34, 35], [29, 32, 34]]⟩,
  ⟨[(3, 4)], 1, [4, 5], [[4, 5, 29]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [26], [[1, 2, 26]]⟩,
  ⟨[(3, 5)], 2, [25, 28], [[27, 28, 33], [25, 26, 27]]⟩,
  ⟨[(2, 5)], 2, [16, 21], [[16, 17, 22], [21, 22, 28]]⟩,
  ⟨[(0, 6)], 1, [13, 15], [[13, 15, 18]]⟩,
  ⟨[(1, 6)], 2, [14, 30], [[30, 31, 36], [14, 15, 36]]⟩,
  ⟨[(0, 6), (2, 7)], 2, [20, 23], [[23, 24, 25], [20, 21, 24]]⟩,
  ⟨[(0, 7)], 1, [11, 12], [[11, 12, 14]]⟩,
  ⟨[(2, 7)], 2, [8, 9], [[8, 10, 12], [9, 10, 30]]⟩,
  ⟨[(4, 7)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 3), (1, 7), (2, 8), (3, 4), (4, 8), (5, 7), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2173257, 17, 4, 141641, 1097, 35145, 534857],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [], [15], [], [0], [], [0, 1], [], [], [2], [], [2, 4], [], [], [], [9], [], [], [], [10], [], [6], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21], [10, 11], [15, 16], [0, 1, 3], [0, 1, 2, 3, 4, 7, 8], [0, 1, 2, 3, 4, 7, 8, 9, 19, 21], [0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 18, 19, 21], [20], [2, 4, 8], [9, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0272


open D0272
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
end Bench.D0272
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0280
namespace D0280
noncomputable def patch : Patch := ⟨10, 8, [(0, 1), (0, 9), (0, 13), (1, 2), (1, 10), (1, 13), (2, 3), (2, 10), (3, 4), (3, 10), (3, 11), (4, 5), (4, 11), (5, 6), (5, 11), (5, 14), (6, 7), (6, 12), (6, 14), (7, 8), (7, 12), (8, 9), (8, 12), (8, 15), (8, 17), (9, 13), (9, 17), (10, 11), (10, 13), (10, 14), (10, 16), (11, 14), (12, 14), (12, 15), (13, 16), (13, 17), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 35, 40], [[34, 35, 40]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 40]]⟩,
  ⟨[(1, 3)], 1, [25, 26], [[25, 26, 35]]⟩,
  ⟨[(1, 3)], 2, [21, 23], [[21, 24, 26], [23, 24, 39]]⟩,
  ⟨[(0, 4)], 1, [28, 30], [[28, 30, 34]]⟩,
  ⟨[(2, 4)], 2, [29, 36], [[29, 30, 37], [36, 37, 38]]⟩,
  ⟨[(1, 5)], 1, [2], [[1, 2, 25]]⟩,
  ⟨[(2, 4)], 2, [0, 4], [[4, 5, 28], [0, 2, 5]]⟩,
  ⟨[(0, 4), (1, 5)], 2, [22, 32], [[32, 33, 36], [22, 23, 33]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 32]]⟩,
  ⟨[(4, 6)], 2, [16, 19], [[19, 20, 22], [16, 17, 20]]⟩,
  ⟨[(2, 6)], 1, [27, 31], [[27, 29, 31]]⟩,
  ⟨[(4, 6)], 2, [13, 14], [[14, 15, 31], [13, 15, 18]]⟩,
  ⟨[(4, 7)], 1, [9, 10], [[9, 10, 27]]⟩,
  ⟨[(1, 8)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(1, 7), (4, 8)], 2, [8, 11], [[11, 12, 14], [8, 10, 12]]⟩,
  ⟨[(2, 4), (3, 7), (4, 8), (5, 6), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 1097, 141641, 4, 35145, 8989001, 1073741841, 17377609],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [], [], [], [14], [], [3], [], [2, 3], [], [], [1], [], [0, 1], [], [], [], [6], [], [9], [], [8, 9], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23], [19], [2, 3, 4], [13, 14], [0, 1, 2, 3, 4, 5, 7], [], [0, 1, 5], [6, 10], [8, 9, 12], [13, 14, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 22, 23], [6, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 5, 7, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 20, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0280


open D0280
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
end Bench.D0280
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D1569
namespace D1569
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 16), (1, 2), (1, 13), (1, 16), (2, 3), (2, 13), (2, 14), (3, 4), (3, 14), (4, 5), (4, 12), (4, 14), (4, 15), (5, 6), (5, 11), (5, 15), (6, 7), (6, 11), (7, 8), (7, 10), (7, 11), (8, 9), (8, 10), (9, 10), (9, 16), (10, 11), (10, 12), (10, 13), (10, 15), (10, 16), (11, 15), (12, 13), (12, 14), (12, 15), (13, 14), (13, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 26], [[1, 2, 26]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 37], [[4, 5, 37]]⟩,
  ⟨[(0, 2)], 2, [25, 29], [[25, 26, 31], [29, 31, 37]]⟩,
  ⟨[(0, 3)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[], 1, [8, 36], [[7, 8, 36]]⟩,
  ⟨[(4, 5)], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[(4, 6)], 1, [33, 34], [[33, 34, 36]]⟩,
  ⟨[(4, 6)], 2, [9, 12], [[12, 13, 34], [9, 10, 13]]⟩,
  ⟨[(0, 6), (4, 7)], 2, [28], [[28, 29, 33]]⟩,
  ⟨[(4, 5)], 2, [14, 30], [[12, 14, 35], [28, 30, 35]]⟩,
  ⟨[(5, 6)], 1, [11, 17], [[11, 14, 17]]⟩,
  ⟨[(5, 6)], 2, [16, 27], [[16, 17, 32], [27, 30, 32]]⟩,
  ⟨[(2, 7)], 1, [23, 24], [[23, 24, 25]]⟩,
  ⟨[(2, 7)], 2, [20, 22], [[20, 21, 24], [21, 22, 27]]⟩,
  ⟨[(6, 7)], 2, [15, 18], [[15, 16, 19], [18, 19, 22]]⟩,
  ⟨[(0, 1), (1, 3), (2, 4), (4, 5), (5, 7), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2394697, 68169, 4681, 17, 265, 16969, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [], [20], [], [16], [], [], [14], [], [], [12, 14], [], [], [], [7], [], [0], [], [], [0, 1], [], [2], [2, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [0, 1, 3], [0, 1, 3, 5, 6, 7, 8, 9], [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [0, 1, 3, 5, 6, 7], [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20], [5, 7], [11, 12, 13, 14, 15, 16], [11, 12, 14], [8], [15, 16], [19, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1569


open D1569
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
end Bench.D1569
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D1573
namespace D1573
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 16), (1, 2), (1, 10), (1, 16), (2, 3), (2, 10), (2, 13), (3, 4), (3, 13), (4, 5), (4, 13), (4, 15), (5, 6), (5, 14), (5, 15), (6, 7), (6, 12), (6, 14), (7, 8), (7, 11), (7, 12), (8, 9), (8, 11), (9, 11), (9, 16), (10, 11), (10, 12), (10, 13), (10, 14), (10, 15), (10, 16), (11, 12), (11, 16), (12, 14), (13, 15), (14, 15)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [7, 8, 29], [[7, 8, 29]]⟩,
  ⟨[(1, 2)], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[(1, 3)], 1, [31, 36], [[29, 31, 36]]⟩,
  ⟨[(1, 3)], 2, [9, 13], [[9, 10, 12], [12, 13, 36]]⟩,
  ⟨[], 1, [11, 16], [[11, 13, 16]]⟩,
  ⟨[(1, 4)], 2, [15, 30], [[15, 16, 37], [30, 31, 37]]⟩,
  ⟨[(4, 5)], 1, [14, 19], [[14, 15, 19]]⟩,
  ⟨[(4, 5)], 2, [18, 28], [[18, 19, 35], [28, 30, 35]]⟩,
  ⟨[], 1, [27, 33], [[27, 28, 33]]⟩,
  ⟨[(6, 7)], 1, [32, 34], [[27, 32, 34]]⟩,
  ⟨[(0, 8)], 2, [3, 5], [[3, 4, 7], [4, 5, 32]]⟩,
  ⟨[(0, 8)], 1, [25, 26], [[25, 26, 34]]⟩,
  ⟨[], 1, [2], [[1, 2, 26]]⟩,
  ⟨[(0, 8)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(5, 7), (6, 8)], 2, [17, 21], [[17, 18, 22], [21, 22, 33]]⟩,
  ⟨[(0, 7)], 2, [20, 23], [[23, 24, 25], [20, 21, 24]]⟩,
  ⟨[(0, 6), (1, 5), (4, 5)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 2247241, 281161, 265, 35401, 8777, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [], [4], [], [7], [], [], [20], [], [17, 20], [], [], [], [16], [], [], [13], [], [], [2], [], [1], [0, 1], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [2, 3, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [7, 21], [7, 14, 15, 16, 17, 18, 19, 20, 21], [7, 17, 18, 19, 20, 21], [4, 8], [2, 3], [2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [11, 13], [17, 18, 20], [14, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1573


open D1573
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
end Bench.D1573
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D1585
namespace D1585
noncomputable def patch : Patch := ⟨10, 8, [(0, 1), (0, 9), (0, 17), (1, 2), (1, 12), (1, 13), (1, 17), (2, 3), (2, 11), (2, 13), (3, 4), (3, 11), (4, 5), (4, 11), (4, 16), (5, 6), (5, 15), (5, 16), (6, 7), (6, 15), (7, 8), (7, 10), (7, 15), (8, 9), (8, 10), (9, 10), (9, 17), (10, 12), (10, 14), (10, 15), (10, 16), (10, 17), (11, 13), (11, 14), (11, 16), (12, 13), (12, 14), (12, 17), (13, 14), (14, 16), (15, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [27, 28, 36], [[27, 28, 36]]⟩,
  ⟨[], 1, [35, 38], [[35, 36, 38]]⟩,
  ⟨[(1, 3)], 1, [30, 39], [[28, 30, 39]]⟩,
  ⟨[(1, 3)], 2, [32, 34], [[32, 33, 38], [33, 34, 39]]⟩,
  ⟨[(2, 4)], 1, [4, 5], [[4, 5, 35]]⟩,
  ⟨[(0, 5)], 2, [6, 31], [[27, 31, 37], [4, 6, 37]]⟩,
  ⟨[(0, 4), (3, 5)], 2, [3, 8], [[3, 5, 9], [8, 9, 32]]⟩,
  ⟨[(3, 5)], 1, [25, 26], [[25, 26, 31]]⟩,
  ⟨[], 1, [2], [[1, 2, 26]]⟩,
  ⟨[(0, 5)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(2, 5)], 1, [13, 14], [[13, 14, 34]]⟩,
  ⟨[(3, 6)], 2, [7, 10], [[7, 8, 11], [10, 11, 13]]⟩,
  ⟨[(3, 6)], 1, [12, 17], [[12, 14, 17]]⟩,
  ⟨[(1, 6)], 2, [16, 29], [[16, 17, 40], [29, 30, 40]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 29]]⟩,
  ⟨[(0, 8)], 2, [20, 23], [[20, 21, 24], [23, 24, 25]]⟩,
  ⟨[(0, 7), (6, 8)], 2, [15, 18], [[18, 19, 22], [15, 16, 19]]⟩,
  ⟨[(0, 2), (1, 4), (2, 5), (5, 7), (6, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2397321, 265, 17, 33, 270832777, 70793, 17545, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [], [], [], [], [11], [], [], [14], [], [8], [], [8, 9], [], [], [], [7], [], [1], [], [], [0, 1], [], [2], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 4, 5, 6, 7, 8, 9, 10, 14, 15, 18, 19, 20, 21, 22, 23], [], [0, 1, 4], [0, 1, 4, 5, 6, 7], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [14, 15], [0, 1, 4, 5, 6, 7, 8, 9, 10, 20, 21], [8, 9, 10], [18], [0, 1, 4, 5, 6, 7, 8, 9, 10, 14, 15, 18, 19, 20, 21, 22], [11, 17], [0, 1, 4, 5, 6, 7, 8, 9, 10, 14, 15, 19, 20, 21], [0, 1, 4, 5, 6, 7, 21], [5, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1585


open D1585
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
end Bench.D1585
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D1586
namespace D1586
noncomputable def patch : Patch := ⟨10, 8, [(0, 1), (0, 9), (0, 10), (1, 2), (1, 10), (1, 17), (2, 3), (2, 12), (2, 13), (2, 17), (3, 4), (3, 11), (3, 13), (4, 5), (4, 11), (5, 6), (5, 11), (5, 15), (6, 7), (6, 15), (7, 8), (7, 15), (7, 16), (8, 9), (8, 16), (9, 10), (9, 16), (10, 16), (10, 17), (11, 13), (11, 14), (11, 15), (12, 13), (12, 14), (12, 16), (12, 17), (13, 14), (14, 15), (14, 16), (15, 16), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 25], [[1, 2, 25]]⟩,
  ⟨[], 1, [26, 27], [[25, 26, 27]]⟩,
  ⟨[], 1, [28, 40], [[27, 28, 40]]⟩,
  ⟨[(0, 3)], 2, [0, 5], [[0, 2, 4], [4, 5, 28]]⟩,
  ⟨[], 1, [3, 9], [[3, 5, 9]]⟩,
  ⟨[(0, 3)], 2, [7, 34], [[7, 9, 35], [34, 35, 40]]⟩,
  ⟨[(3, 4)], 1, [8, 32], [[7, 8, 32]]⟩,
  ⟨[(3, 4)], 2, [36, 38], [[32, 33, 36], [33, 34, 38]]⟩,
  ⟨[(4, 5)], 1, [29, 30], [[29, 30, 36]]⟩,
  ⟨[(4, 5)], 2, [31, 39], [[30, 31, 37], [37, 38, 39]]⟩,
  ⟨[(3, 5), (4, 6)], 2, [6, 11], [[11, 12, 29], [6, 8, 12]]⟩,
  ⟨[(3, 6)], 1, [16, 17], [[16, 17, 31]]⟩,
  ⟨[(3, 7)], 2, [10, 13], [[13, 14, 16], [10, 11, 14]]⟩,
  ⟨[(4, 7)], 1, [21, 22], [[21, 22, 39]]⟩,
  ⟨[(3, 8)], 2, [15, 18], [[18, 19, 21], [15, 17, 19]]⟩,
  ⟨[(1, 7), (3, 8)], 2, [20, 23], [[20, 22, 24], [23, 24, 26]]⟩,
  ⟨[(0, 2), (1, 2), (2, 5), (3, 6)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 2121, 137, 265, 1073743945, 140361, 4498505, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [], [], [19], [], [], [], [], [18], [], [], [9], [], [6], [], [5, 6], [], [], [3], [], [2, 3], [], [], [0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [19, 20], [8, 9], [], [5, 6, 7], [15], [8, 9, 12, 13, 15], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 18], [8, 9, 12], [5, 6, 7, 10], [2, 3, 4, 5, 6, 7, 10, 11], [2, 3, 4], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1586


open D1586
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
end Bench.D1586
end
