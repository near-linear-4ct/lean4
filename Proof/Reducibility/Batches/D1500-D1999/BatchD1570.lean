import Routes10
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D1570
namespace D1570
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 16), (1, 2), (1, 12), (1, 16), (2, 3), (2, 12), (3, 4), (3, 12), (3, 13), (4, 5), (4, 13), (5, 6), (5, 10), (5, 13), (6, 7), (6, 10), (7, 8), (7, 10), (7, 11), (7, 15), (8, 9), (8, 14), (8, 15), (9, 14), (9, 16), (10, 11), (10, 13), (11, 12), (11, 13), (11, 15), (12, 13), (12, 14), (12, 15), (12, 16), (14, 15), (14, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [20, 21, 31], [[20, 21, 31]]⟩,
  ⟨[], 1, [29, 34], [[29, 31, 34]]⟩,
  ⟨[(2, 3)], 1, [30, 32], [[29, 30, 32]]⟩,
  ⟨[(0, 4)], 2, [19, 28], [[19, 20, 27], [27, 28, 30]]⟩,
  ⟨[(2, 4)], 1, [33, 36], [[33, 34, 36]]⟩,
  ⟨[(1, 4)], 2, [18, 23], [[18, 21, 24], [23, 24, 36]]⟩,
  ⟨[], 1, [22, 25], [[22, 23, 25]]⟩,
  ⟨[(1, 5)], 2, [26, 35], [[25, 26, 37], [33, 35, 37]]⟩,
  ⟨[(5, 6)], 1, [2], [[1, 2, 26]]⟩,
  ⟨[], 2, [0, 4], [[0, 2, 5], [4, 5, 35]]⟩,
  ⟨[(3, 6)], 1, [16, 17], [[16, 17, 19]]⟩,
  ⟨[(2, 6)], 2, [13, 15], [[14, 15, 28], [13, 14, 17]]⟩,
  ⟨[(0, 7)], 1, [9, 10], [[9, 10, 32]]⟩,
  ⟨[(0, 7)], 2, [8, 11], [[8, 10, 12], [11, 12, 15]]⟩,
  ⟨[(0, 7), (3, 8)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(0, 5), (1, 7), (2, 8), (3, 5), (4, 5), (5, 6), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 1124681, 17, 1097, 8726857, 2173257, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [], [8], [], [1], [], [0, 1], [], [], [2], [], [], [2, 3], [], [6], [], [6, 7], [], [], [], [], [14], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [6, 7, 17], [2, 3, 5], [0, 1, 2, 3, 4, 5, 6, 7, 17, 18, 19], [2, 3, 5, 6, 7, 17, 18], [21], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 14, 15, 16, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 17, 18, 19, 20, 21], [8, 9], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 16, 17, 18, 19, 20, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1570


open D1570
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
end Bench.D1570
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D1572
namespace D1572
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 16), (1, 2), (1, 13), (1, 16), (2, 3), (2, 12), (2, 13), (3, 4), (3, 12), (3, 15), (4, 5), (4, 10), (4, 15), (5, 6), (5, 10), (6, 7), (6, 10), (6, 14), (7, 8), (7, 11), (7, 14), (8, 9), (8, 11), (9, 11), (9, 16), (10, 14), (10, 15), (11, 12), (11, 13), (11, 14), (11, 15), (11, 16), (12, 13), (12, 15), (13, 16), (14, 15)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 26], [[1, 2, 26]]⟩,
  ⟨[], 1, [25, 33], [[25, 26, 33]]⟩,
  ⟨[(0, 2)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 2, [4, 30], [[4, 5, 36], [30, 33, 36]]⟩,
  ⟨[], 1, [29, 34], [[29, 30, 34]]⟩,
  ⟨[(2, 3)], 2, [3, 7], [[7, 8, 34], [3, 4, 8]]⟩,
  ⟨[(2, 4)], 1, [32, 35], [[29, 32, 35]]⟩,
  ⟨[(4, 5)], 1, [31, 37], [[31, 32, 37]]⟩,
  ⟨[(5, 6)], 1, [21, 22], [[21, 22, 31]]⟩,
  ⟨[(1, 7)], 2, [20, 23], [[20, 21, 24], [23, 24, 25]]⟩,
  ⟨[(2, 6), (4, 7)], 2, [6, 11], [[6, 7, 10], [10, 11, 35]]⟩,
  ⟨[(1, 7)], 1, [17, 19], [[17, 19, 22]]⟩,
  ⟨[(5, 7)], 2, [18, 28], [[18, 19, 27], [27, 28, 37]]⟩,
  ⟨[(1, 7)], 2, [9, 13], [[13, 14, 28], [9, 11, 14]]⟩,
  ⟨[(1, 7)], 2, [12, 15], [[12, 13, 16], [15, 16, 18]]⟩,
  ⟨[(1, 3), (2, 6), (4, 7), (5, 8), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[8777, 2265673, 137, 17, 561737, 2121, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [], [19], [], [], [15], [], [7], [], [], [], [3], [], [0], [], [0, 1], [], [], [], [6], [], [9], [9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [0, 1, 4], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16], [6, 11], [0, 1, 2, 3, 4, 5, 6, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19], [14, 15], [7, 8], [17, 19], [0, 1, 2, 3, 4, 5]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1572


open D1572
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
end Bench.D1572
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D1574
namespace D1574
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 15), (1, 2), (1, 13), (1, 15), (2, 3), (2, 13), (2, 14), (3, 4), (3, 14), (4, 5), (4, 12), (4, 14), (5, 6), (5, 11), (5, 12), (6, 7), (6, 11), (7, 8), (7, 10), (7, 11), (8, 9), (8, 10), (8, 16), (9, 15), (9, 16), (10, 11), (10, 12), (10, 16), (11, 12), (12, 13), (12, 14), (12, 15), (12, 16), (13, 14), (13, 15), (15, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 25], [[1, 2, 25]]⟩,
  ⟨[], 1, [26, 37], [[25, 26, 37]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 37]]⟩,
  ⟨[(2, 3)], 1, [31, 36], [[31, 33, 36]]⟩,
  ⟨[(0, 3)], 2, [0, 4], [[4, 5, 36], [0, 2, 5]]⟩,
  ⟨[(1, 4)], 1, [22, 24], [[22, 24, 26]]⟩,
  ⟨[(2, 4)], 2, [23, 28], [[28, 29, 34], [23, 24, 29]]⟩,
  ⟨[(0, 5)], 1, [32, 35], [[31, 32, 35]]⟩,
  ⟨[(1, 5)], 2, [3, 8], [[3, 4, 7], [7, 8, 35]]⟩,
  ⟨[], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[(1, 6)], 2, [9, 12], [[12, 13, 32], [9, 10, 13]]⟩,
  ⟨[], 1, [11, 16], [[11, 12, 16]]⟩,
  ⟨[(0, 7)], 2, [15, 27], [[27, 28, 30], [15, 16, 30]]⟩,
  ⟨[(4, 7)], 2, [19, 21], [[19, 20, 23], [20, 21, 27]]⟩,
  ⟨[(4, 7)], 2, [14, 17], [[17, 18, 21], [14, 15, 18]]⟩,
  ⟨[(0, 3), (1, 5), (2, 5), (3, 6), (4, 6), (5, 7), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1198665, 35401, 4681, 17, 265, 4, 17451593],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [], [17], [], [10], [], [], [9], [], [], [8, 9], [], [], [6], [], [1], [], [], [0, 1], [], [2], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [15], [0, 1, 3], [0, 1, 3, 4, 5, 6], [2, 14], [5, 6], [7, 8, 9, 10, 11, 12], [7, 8, 9], [7, 8, 9, 10, 11, 12, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 13, 14], [10, 11], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1574


open D1574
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
end Bench.D1574
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0012
namespace D0012
noncomputable def patch : Patch := ⟨10, 8, [(0, 1), (0, 9), (0, 15), (1, 2), (1, 15), (1, 16), (2, 3), (2, 16), (3, 4), (3, 13), (3, 16), (4, 5), (4, 10), (4, 13), (4, 14), (5, 6), (5, 11), (5, 14), (6, 7), (6, 11), (7, 8), (7, 11), (7, 12), (8, 9), (8, 10), (8, 12), (8, 17), (9, 15), (9, 17), (10, 12), (10, 13), (10, 14), (10, 17), (11, 12), (11, 14), (12, 14), (13, 15), (13, 16), (13, 17), (15, 16), (15, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [30, 32, 38], [[30, 32, 38]]⟩,
  ⟨[(0, 2)], 1, [12, 13], [[12, 13, 30]]⟩,
  ⟨[(1, 3)], 1, [24, 26], [[24, 26, 32]]⟩,
  ⟨[(3, 4)], 1, [25, 29], [[24, 25, 29]]⟩,
  ⟨[(2, 4)], 2, [14, 35], [[29, 31, 35], [12, 14, 31]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 35]]⟩,
  ⟨[(4, 5)], 2, [11, 16], [[16, 17, 34], [11, 14, 17]]⟩,
  ⟨[(2, 5), (4, 6)], 2, [20, 21], [[20, 22, 25], [21, 22, 33]]⟩,
  ⟨[(4, 5)], 2, [15, 18], [[18, 19, 21], [15, 16, 19]]⟩,
  ⟨[(0, 6)], 1, [36, 40], [[36, 38, 40]]⟩,
  ⟨[(3, 6)], 2, [23, 27], [[27, 28, 40], [23, 26, 28]]⟩,
  ⟨[], 1, [2], [[1, 2, 27]]⟩,
  ⟨[], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(3, 7)], 2, [5, 37], [[4, 5, 39], [36, 37, 39]]⟩,
  ⟨[(1, 7)], 2, [8, 10], [[9, 10, 37], [8, 9, 13]]⟩,
  ⟨[(1, 7)], 2, [3, 6], [[6, 7, 10], [3, 5, 7]]⟩,
  ⟨[(0, 3), (1, 7), (2, 8), (3, 7), (4, 8), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4425, 67913, 4491593, 585, 16713, 4, 33, 68454729],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [], [], [6], [], [], [1], [], [], [0, 1], [], [], [3], [], [], [], [16], [], [12], [], [11, 12], [], [], [11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [13], [], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [9], [11, 12, 14, 15, 16, 17, 18, 19], [3, 22], [19], [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [11, 12, 14], [15, 16], [11, 12, 14, 15, 16, 17], [0, 1, 2, 4, 5, 6], [0, 1, 2], [3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [4, 6], [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0012


open D0012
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
end Bench.D0012
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0049
namespace D0049
noncomputable def patch : Patch := ⟨10, 8, [(0, 1), (0, 9), (0, 15), (1, 2), (1, 11), (1, 14), (1, 15), (2, 3), (2, 11), (2, 17), (3, 4), (3, 17), (4, 5), (4, 13), (4, 17), (5, 6), (5, 12), (5, 13), (5, 14), (6, 7), (6, 10), (6, 12), (7, 8), (7, 10), (7, 16), (8, 9), (8, 16), (9, 15), (9, 16), (10, 12), (10, 15), (10, 16), (11, 13), (11, 14), (11, 17), (12, 14), (12, 15), (13, 14), (13, 17), (14, 15), (15, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 27], [[1, 2, 27]]⟩,
  ⟨[], 1, [28, 40], [[27, 28, 40]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 40]]⟩,
  ⟨[(0, 3)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[(2, 4)], 1, [29, 36], [[29, 30, 36]]⟩,
  ⟨[(2, 4)], 2, [5, 35], [[35, 36, 39], [5, 6, 39]]⟩,
  ⟨[], 1, [16, 18], [[16, 18, 35]]⟩,
  ⟨[(2, 6)], 2, [15, 20], [[15, 16, 21], [20, 21, 29]]⟩,
  ⟨[(4, 6)], 1, [4, 33], [[4, 5, 33]]⟩,
  ⟨[(2, 6)], 2, [17, 32], [[17, 18, 37], [32, 33, 37]]⟩,
  ⟨[(6, 7)], 1, [12, 13], [[12, 13, 17]]⟩,
  ⟨[(6, 7)], 2, [14, 34], [[32, 34, 38], [13, 14, 38]]⟩,
  ⟨[(2, 7)], 2, [3, 9], [[3, 4, 8], [8, 9, 34]]⟩,
  ⟨[(0, 7), (4, 8)], 2, [19, 24], [[23, 24, 31], [19, 20, 23]]⟩,
  ⟨[(2, 7), (4, 8)], 2, [7, 10], [[7, 9, 11], [10, 11, 14]]⟩,
  ⟨[(1, 7), (4, 8)], 2, [22, 25], [[22, 24, 26], [25, 26, 28]]⟩,
  ⟨[(0, 3), (1, 3), (2, 3), (3, 4), (4, 6)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1086601, 17, 70793, 9353, 33, 4, 17339529, 521],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [], [], [], [], [20], [], [6], [], [], [2], [], [], [2, 3], [], [], [10], [2, 3, 6, 7, 8, 9, 10, 11, 12, 13], [], [], [14], [], [5], [], [], [0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1], [14, 15], [2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [4, 5], [2, 3, 6, 7, 8, 9], [13], [6, 7], [2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 16], [2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20], [2, 3, 6, 7, 8, 9, 12, 13], [2, 3, 9], [18, 20], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0049


open D0049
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
end Bench.D0049
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0052
namespace D0052
noncomputable def patch : Patch := ⟨10, 6, [(0, 1), (0, 9), (0, 15), (1, 2), (1, 13), (1, 15), (2, 3), (2, 13), (3, 4), (3, 13), (3, 14), (4, 5), (4, 14), (5, 6), (5, 12), (5, 14), (6, 7), (6, 10), (6, 12), (7, 8), (7, 10), (8, 9), (8, 10), (8, 11), (9, 11), (9, 15), (10, 11), (10, 12), (11, 12), (11, 13), (11, 15), (12, 13), (12, 14), (13, 14), (13, 15)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 25], [[1, 2, 25]]⟩,
  ⟨[], 1, [24, 30], [[24, 25, 30]]⟩,
  ⟨[], 1, [29, 34], [[29, 30, 34]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[0, 2, 5], [4, 5, 34]]⟩,
  ⟨[(1, 3)], 1, [21, 23], [[21, 23, 24]]⟩,
  ⟨[], 1, [22, 26], [[22, 23, 26]]⟩,
  ⟨[(0, 4)], 2, [27, 31], [[28, 29, 31], [26, 27, 28]]⟩,
  ⟨[(4, 5)], 1, [17, 18], [[17, 18, 27]]⟩,
  ⟨[(0, 6)], 2, [16, 19], [[16, 17, 20], [19, 20, 22]]⟩,
  ⟨[(4, 6)], 1, [32, 33], [[31, 32, 33]]⟩,
  ⟨[(0, 7)], 2, [13, 15], [[14, 15, 32], [13, 14, 18]]⟩,
  ⟨[(0, 7)], 1, [9, 10], [[9, 10, 33]]⟩,
  ⟨[(1, 8)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(0, 7), (1, 8)], 2, [8, 11], [[11, 12, 15], [8, 10, 12]]⟩,
  ⟨[(0, 2), (1, 2), (3, 7), (4, 8), (5, 6), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[141641, 8989001, 18761, 17, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [], [], [], [15], [], [3], [], [2, 3], [], [], [1], [], [], [0, 1], [], [], [6], [], [8], [], [8, 9], [], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [8, 9, 13], [6, 10], [6, 8, 9, 10, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17], [0, 1, 2, 3, 4, 5, 7], [0, 1, 5], [2, 3, 4], [15, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0052


open D0052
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
end Bench.D0052
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0060
namespace D0060
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 13), (1, 2), (1, 10), (1, 13), (1, 16), (2, 3), (2, 10), (2, 12), (3, 4), (3, 12), (4, 5), (4, 11), (4, 12), (5, 6), (5, 11), (6, 7), (6, 11), (6, 15), (7, 8), (7, 15), (8, 9), (8, 14), (8, 15), (9, 13), (9, 14), (10, 11), (10, 12), (10, 15), (10, 16), (11, 12), (11, 15), (13, 14), (13, 16), (14, 15), (14, 16), (15, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 25], [[1, 2, 25]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 1, [26, 33], [[25, 26, 33]]⟩,
  ⟨[(0, 2)], 2, [6, 36], [[5, 6, 34], [33, 34, 36]]⟩,
  ⟨[(2, 3)], 1, [4, 30], [[4, 6, 30]]⟩,
  ⟨[(2, 3)], 2, [29, 35], [[35, 36, 37], [29, 30, 37]]⟩,
  ⟨[(0, 3)], 2, [22, 24], [[23, 24, 35], [22, 23, 26]]⟩,
  ⟨[(0, 4)], 1, [27, 32], [[27, 29, 32]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 32]]⟩,
  ⟨[(0, 5)], 2, [17, 20], [[20, 21, 24], [17, 19, 21]]⟩,
  ⟨[(4, 6)], 1, [28, 31], [[27, 28, 31]]⟩,
  ⟨[(2, 7)], 2, [3, 9], [[8, 9, 28], [3, 4, 8]]⟩,
  ⟨[], 1, [7, 11], [[7, 9, 11]]⟩,
  ⟨[(2, 7)], 2, [10, 13], [[10, 11, 14], [13, 14, 31]]⟩,
  ⟨[(0, 7)], 2, [12, 15], [[15, 16, 18], [12, 13, 16]]⟩,
  ⟨[(0, 1), (1, 6), (3, 6), (4, 7), (5, 8), (6, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 9353, 521, 4, 9606281, 562313, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [], [20], [], [], [6], [], [], [4], [], [], [2, 4], [], [1], [], [0, 1], [], [], [9], [], [], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [13], [2, 3, 4, 5, 6, 7], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11], [16], [2, 3, 4], [0, 1, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20], [17, 20], [8, 9, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 15, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0060


open D0060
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
end Bench.D0060
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D1567
namespace D1567
noncomputable def patch : Patch := ⟨10, 8, [(0, 1), (0, 9), (0, 12), (1, 2), (1, 10), (1, 12), (1, 16), (2, 3), (2, 10), (2, 17), (3, 4), (3, 17), (4, 5), (4, 15), (4, 17), (5, 6), (5, 14), (5, 15), (5, 16), (6, 7), (6, 14), (7, 8), (7, 13), (7, 14), (8, 9), (8, 11), (8, 13), (9, 11), (9, 12), (10, 15), (10, 16), (10, 17), (11, 12), (11, 13), (11, 16), (12, 16), (13, 14), (13, 16), (14, 16), (15, 16), (15, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [27, 28, 32], [[27, 28, 32]]⟩,
  ⟨[], 1, [34, 35], [[32, 34, 35]]⟩,
  ⟨[(0, 3)], 1, [24, 25], [[24, 25, 27]]⟩,
  ⟨[(2, 3)], 2, [26, 37], [[25, 26, 33], [33, 34, 37]]⟩,
  ⟨[(1, 4)], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(0, 3)], 2, [0, 6], [[5, 6, 35], [0, 2, 5]]⟩,
  ⟨[(0, 4)], 1, [21, 22], [[21, 22, 26]]⟩,
  ⟨[(1, 4)], 2, [23, 38], [[22, 23, 36], [36, 37, 38]]⟩,
  ⟨[(0, 5)], 1, [4, 30], [[4, 6, 30]]⟩,
  ⟨[(0, 6)], 1, [16, 18], [[16, 18, 38]]⟩,
  ⟨[(0, 6)], 2, [17, 29], [[17, 18, 39], [29, 30, 39]]⟩,
  ⟨[], 1, [31, 40], [[29, 31, 40]]⟩,
  ⟨[(6, 7)], 2, [12, 14], [[13, 14, 40], [12, 13, 17]]⟩,
  ⟨[(5, 7), (6, 8)], 2, [3, 9], [[8, 9, 31], [3, 4, 8]]⟩,
  ⟨[(6, 7)], 2, [7, 10], [[7, 9, 11], [10, 11, 14]]⟩,
  ⟨[(0, 7), (4, 8)], 2, [15, 19], [[15, 16, 20], [19, 20, 23]]⟩,
  ⟨[(0, 3), (1, 6), (2, 3), (3, 4), (4, 5), (5, 7), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 36213897, 4, 4756617, 70793, 9353, 65, 521],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [], [], [], [17], [], [], [5], [], [], [2], [], [], [2, 3], [], [], [7], [2, 3, 4, 5, 6, 7, 8, 9, 10, 12], [], [0], [], [], [0, 1], [], [], [15], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23], [2, 3, 4, 5, 6, 8], [12], [4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22], [15, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20], [16, 17], [0, 1, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [2, 3, 4, 5, 6, 8, 10, 12], [2, 3, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1567


open D1567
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
end Bench.D1567
end
