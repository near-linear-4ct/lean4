import Routes10
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0061
namespace D0061
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 16), (1, 2), (1, 11), (1, 14), (1, 16), (2, 3), (2, 14), (3, 4), (3, 12), (3, 14), (4, 5), (4, 12), (5, 6), (5, 12), (5, 15), (6, 7), (6, 15), (7, 8), (7, 10), (7, 13), (7, 15), (8, 9), (8, 13), (9, 13), (9, 16), (10, 11), (10, 12), (10, 13), (10, 15), (11, 12), (11, 13), (11, 14), (11, 16), (12, 14), (12, 15), (13, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 26], [[1, 2, 26]]⟩,
  ⟨[(0, 1)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[], 1, [4, 34], [[4, 6, 34]]⟩,
  ⟨[(0, 2)], 2, [25, 32], [[25, 26, 37], [32, 34, 37]]⟩,
  ⟨[(0, 3)], 1, [5, 33], [[4, 5, 33]]⟩,
  ⟨[], 1, [31, 35], [[31, 33, 35]]⟩,
  ⟨[(0, 5)], 2, [28, 29], [[27, 28, 31], [27, 29, 32]]⟩,
  ⟨[(0, 5)], 1, [10, 11], [[10, 11, 35]]⟩,
  ⟨[(3, 5)], 2, [3, 7], [[3, 5, 8], [7, 8, 11]]⟩,
  ⟨[(2, 6)], 1, [23, 24], [[23, 24, 25]]⟩,
  ⟨[(0, 6)], 2, [19, 20], [[20, 21, 29], [19, 21, 24]]⟩,
  ⟨[(4, 6)], 2, [22, 36], [[28, 30, 36], [20, 22, 30]]⟩,
  ⟨[(3, 7)], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[(3, 7)], 2, [12, 16], [[12, 13, 15], [15, 16, 36]]⟩,
  ⟨[(6, 7)], 2, [14, 17], [[17, 18, 22], [14, 16, 18]]⟩,
  ⟨[(0, 1), (1, 5), (4, 6), (5, 7), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1200777, 17, 1161, 2249353, 33, 70281, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [], [], [20], [], [10], [], [], [10, 11], [], [4], [], [2, 4], [], [], [1], [], [], [], [0, 1], [], [8], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 15, 16], [0, 1, 2, 3, 4, 5, 6], [7], [0, 1, 6], [10, 11, 12, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16], [16], [19, 20], [10, 11, 12], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0061


open D0061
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
end Bench.D0061
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0062
namespace D0062
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 16), (1, 2), (1, 14), (1, 16), (2, 3), (2, 12), (2, 14), (3, 4), (3, 12), (4, 5), (4, 12), (4, 13), (4, 15), (5, 6), (5, 13), (6, 7), (6, 11), (6, 13), (7, 8), (7, 11), (8, 9), (8, 10), (8, 11), (9, 10), (9, 16), (10, 11), (10, 13), (10, 14), (10, 15), (10, 16), (11, 13), (12, 14), (12, 15), (13, 15), (14, 15), (14, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 36], [[33, 34, 36]]⟩,
  ⟨[(0, 2)], 1, [7, 8], [[7, 8, 33]]⟩,
  ⟨[], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[], 1, [5, 37], [[4, 5, 37]]⟩,
  ⟨[(0, 4)], 2, [30, 31], [[29, 30, 36], [29, 31, 37]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 31]]⟩,
  ⟨[], 1, [2], [[1, 2, 26]]⟩,
  ⟨[(0, 5)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 5)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(1, 5)], 2, [9, 14], [[9, 10, 12], [12, 14, 34]]⟩,
  ⟨[(4, 6)], 1, [28, 35], [[28, 30, 35]]⟩,
  ⟨[(0, 7)], 1, [22, 23], [[22, 23, 25]]⟩,
  ⟨[(6, 7)], 2, [24, 32], [[27, 28, 32], [23, 24, 27]]⟩,
  ⟨[(0, 7), (4, 8)], 2, [13], [[13, 14, 35]]⟩,
  ⟨[(0, 7)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[(4, 7)], 2, [17, 19], [[18, 19, 32], [17, 18, 21]]⟩,
  ⟨[(0, 7)], 2, [11, 15], [[11, 13, 16], [15, 16, 19]]⟩,
  ⟨[(0, 2), (1, 3), (2, 3), (3, 5), (4, 7), (5, 8), (6, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9603657, 297545, 137, 8777, 17, 16969, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [], [13], [], [], [19], [], [12], [], [10, 12], [], [], [], [0], [], [], [0, 1], [], [3], [], [], [3, 4], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21], [3, 4, 7], [0, 1, 2, 3, 4, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 16, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 9], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21], [0, 1, 2], [19, 20], [10, 11, 12], [5], [10, 11, 12, 19, 20, 21], [13, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0062


open D0062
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
end Bench.D0062
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0068
namespace D0068
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 16), (1, 2), (1, 15), (1, 16), (2, 3), (2, 13), (2, 15), (3, 4), (3, 13), (3, 14), (4, 5), (4, 12), (4, 14), (5, 6), (5, 12), (6, 7), (6, 11), (6, 12), (7, 8), (7, 11), (8, 9), (8, 10), (8, 11), (9, 10), (9, 16), (10, 11), (10, 13), (10, 14), (10, 15), (10, 16), (11, 12), (11, 14), (12, 14), (13, 14), (13, 15), (15, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 4, 8], [[3, 4, 8]]⟩,
  ⟨[(1, 2)], 1, [5, 37], [[4, 5, 37]]⟩,
  ⟨[(1, 3)], 1, [7, 36], [[7, 8, 36]]⟩,
  ⟨[(1, 3)], 2, [28, 31], [[30, 31, 37], [28, 30, 36]]⟩,
  ⟨[(3, 4)], 1, [29, 35], [[28, 29, 35]]⟩,
  ⟨[(1, 4)], 2, [6, 11], [[10, 11, 35], [6, 7, 10]]⟩,
  ⟨[(1, 5)], 1, [27, 33], [[27, 29, 33]]⟩,
  ⟨[], 1, [32, 34], [[32, 33, 34]]⟩,
  ⟨[(1, 6)], 2, [9, 13], [[13, 14, 34], [9, 11, 14]]⟩,
  ⟨[(3, 7)], 1, [25, 26], [[25, 26, 31]]⟩,
  ⟨[(5, 8)], 2, [22, 24], [[22, 23, 25], [23, 24, 27]]⟩,
  ⟨[(5, 8)], 1, [2], [[1, 2, 26]]⟩,
  ⟨[(2, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(1, 7)], 1, [18, 19], [[18, 19, 32]]⟩,
  ⟨[(3, 7)], 2, [12, 15], [[15, 16, 19], [12, 13, 16]]⟩,
  ⟨[(3, 7), (5, 8)], 2, [17, 20], [[20, 21, 24], [17, 18, 21]]⟩,
  ⟨[(0, 1), (2, 4), (3, 6), (4, 6), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9605705, 299593, 8777, 137, 2121, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [], [5], [], [], [21], [], [15], [], [], [], [11], [], [3], [], [], [2, 3], [], [1], [], [], [0, 1], [7], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [0, 1, 8], [0, 1, 2, 3, 4, 8, 10, 11, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 8, 10, 11, 12, 13], [0, 1, 2, 3, 4, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21], [0, 1, 2, 3, 4, 5, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [2, 3, 4], [2, 3, 4, 10, 11, 12], [10, 11], [14, 15], [19, 21], [5, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0068


open D0068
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
end Bench.D0068
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0071
namespace D0071
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 11), (1, 2), (1, 11), (1, 12), (2, 3), (2, 12), (3, 4), (3, 12), (3, 13), (3, 14), (4, 5), (4, 13), (5, 6), (5, 10), (5, 13), (6, 7), (6, 10), (7, 8), (7, 10), (7, 16), (8, 9), (8, 15), (8, 16), (9, 11), (9, 15), (10, 13), (10, 14), (10, 16), (11, 12), (11, 14), (11, 15), (12, 14), (13, 14), (14, 15), (14, 16), (15, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 25], [[1, 2, 25]]⟩,
  ⟨[], 1, [26, 32], [[25, 26, 32]]⟩,
  ⟨[], 1, [31, 35], [[31, 32, 35]]⟩,
  ⟨[(2, 3)], 1, [30, 33], [[30, 31, 33]]⟩,
  ⟨[(0, 4)], 2, [0, 5], [[0, 2, 4], [4, 5, 30]]⟩,
  ⟨[], 1, [3, 7], [[3, 5, 7]]⟩,
  ⟨[(0, 4)], 2, [6, 11], [[6, 7, 9], [9, 11, 33]]⟩,
  ⟨[(2, 5)], 1, [36, 37], [[35, 36, 37]]⟩,
  ⟨[(1, 5)], 2, [22, 24], [[23, 24, 37], [22, 23, 26]]⟩,
  ⟨[(1, 6)], 1, [28, 29], [[28, 29, 36]]⟩,
  ⟨[(2, 7)], 2, [10, 27], [[27, 28, 34], [10, 11, 34]]⟩,
  ⟨[(1, 6), (2, 7)], 2, [19, 20], [[20, 21, 29], [19, 21, 24]]⟩,
  ⟨[(2, 7)], 1, [15, 16], [[15, 16, 27]]⟩,
  ⟨[(1, 7)], 2, [8, 12], [[8, 10, 13], [12, 13, 16]]⟩,
  ⟨[(1, 7), (2, 8)], 2, [14, 17], [[17, 18, 20], [14, 15, 18]]⟩,
  ⟨[(0, 3), (1, 3), (2, 4), (5, 7), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37193, 4, 33, 1097, 2121, 9064777, 2249033],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [16], [], [], [15], [], [13, 15], [], [], [], [2], [], [], [2, 3], [], [1], [], [0, 1], [], [], [], [6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [11], [2, 3, 4], [2, 3, 4, 7, 8], [0, 1, 5], [16, 17], [13, 14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19], [13, 14, 15], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12], [0, 1, 2, 3, 4, 5, 7, 8, 9], [6, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0071


open D0071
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
end Bench.D0071
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0073
namespace D0073
noncomputable def patch : Patch := ⟨10, 8, [(0, 1), (0, 9), (0, 17), (1, 2), (1, 15), (1, 17), (2, 3), (2, 15), (3, 4), (3, 15), (3, 16), (4, 5), (4, 13), (4, 16), (5, 6), (5, 11), (5, 13), (6, 7), (6, 10), (6, 11), (7, 8), (7, 10), (8, 9), (8, 10), (8, 12), (8, 14), (9, 14), (9, 17), (10, 11), (10, 12), (11, 12), (11, 13), (12, 13), (12, 14), (13, 14), (13, 16), (14, 15), (14, 16), (14, 17), (15, 16), (15, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [18, 19, 28], [[18, 19, 28]]⟩,
  ⟨[(1, 2)], 1, [14, 15], [[14, 15, 19]]⟩,
  ⟨[(1, 3)], 1, [29, 30], [[28, 29, 30]]⟩,
  ⟨[(1, 3)], 2, [16, 32], [[30, 31, 32], [15, 16, 31]]⟩,
  ⟨[(3, 4)], 1, [11, 12], [[11, 12, 16]]⟩,
  ⟨[], 1, [13, 35], [[12, 13, 35]]⟩,
  ⟨[(3, 5)], 2, [33, 37], [[32, 33, 34], [34, 35, 37]]⟩,
  ⟨[(1, 6)], 2, [23, 25], [[23, 24, 29], [24, 25, 33]]⟩,
  ⟨[(1, 6)], 1, [36, 39], [[36, 37, 39]]⟩,
  ⟨[(3, 6)], 2, [8, 9], [[9, 10, 39], [8, 10, 13]]⟩,
  ⟨[(0, 6), (5, 7)], 2, [17, 20], [[17, 18, 21], [20, 21, 23]]⟩,
  ⟨[(1, 7)], 1, [22, 26], [[22, 25, 26]]⟩,
  ⟨[(3, 7)], 2, [27, 40], [[26, 27, 38], [36, 38, 40]]⟩,
  ⟨[(7, 8)], 1, [2], [[1, 2, 27]]⟩,
  ⟨[], 2, [0, 4], [[0, 2, 5], [4, 5, 40]]⟩,
  ⟨[(5, 7)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(0, 5), (1, 7), (2, 8), (3, 5), (5, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[280905, 35145, 17975625, 4425, 34752841, 17, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [], [], [], [2], [], [1], [], [0, 1], [], [], [], [11], [], [], [18], [], [], [22], [], [8], [], [8, 9], [], [], [7], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [22, 23], [8, 9, 13], [8, 9, 13, 21, 22, 23], [18, 20], [8, 9, 13, 18, 19, 20, 21, 22, 23], [14], [8, 9, 13, 14, 15, 18, 19, 20, 21, 22, 23], [11, 17], [0, 1, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 2, 3, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 10], [2, 3]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0073


open D0073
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
end Bench.D0073
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0074
namespace D0074
noncomputable def patch : Patch := ⟨10, 8, [(0, 1), (0, 9), (0, 13), (1, 2), (1, 12), (1, 13), (2, 3), (2, 12), (2, 15), (3, 4), (3, 15), (3, 17), (4, 5), (4, 14), (4, 17), (5, 6), (5, 14), (6, 7), (6, 14), (6, 16), (7, 8), (7, 10), (7, 16), (8, 9), (8, 10), (8, 11), (9, 11), (9, 13), (10, 11), (10, 15), (10, 16), (11, 12), (11, 13), (11, 15), (12, 13), (12, 15), (14, 16), (14, 17), (15, 16), (15, 17), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [7, 8, 35], [[7, 8, 35]]⟩,
  ⟨[], 1, [31, 33], [[31, 33, 35]]⟩,
  ⟨[(2, 3)], 1, [32, 34], [[31, 32, 34]]⟩,
  ⟨[(0, 3)], 2, [3, 5], [[4, 5, 34], [3, 4, 7]]⟩,
  ⟨[(0, 4)], 1, [26, 27], [[26, 27, 32]]⟩,
  ⟨[(4, 5)], 1, [23, 25], [[23, 25, 26]]⟩,
  ⟨[(2, 5)], 2, [24, 29], [[24, 25, 28], [28, 29, 33]]⟩,
  ⟨[(4, 6)], 1, [2], [[1, 2, 27]]⟩,
  ⟨[(0, 5)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(0, 5)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[(4, 5)], 2, [22, 38], [[29, 30, 38], [21, 22, 30]]⟩,
  ⟨[], 1, [39, 40], [[38, 39, 40]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 40]]⟩,
  ⟨[(5, 8)], 2, [17, 18], [[18, 19, 36], [17, 19, 22]]⟩,
  ⟨[(1, 7), (6, 8)], 2, [6, 11], [[10, 11, 39], [6, 8, 10]]⟩,
  ⟨[(5, 7)], 2, [9, 13], [[13, 14, 37], [9, 11, 14]]⟩,
  ⟨[(6, 7)], 2, [12, 15], [[12, 13, 16], [15, 16, 18]]⟩,
  ⟨[(1, 3), (2, 5), (3, 6), (4, 7), (5, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2265673, 34771529, 17, 4, 8777, 265, 561737, 2121],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [], [], [], [13], [], [20], [], [], [5], [], [], [], [3], [], [0], [], [0, 1], [], [], [], [7], [], [12], [], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23], [12, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 20, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 20, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16], [13, 19], [20, 23], [0, 1, 6], [2, 3], [0, 1, 2, 3, 4, 5, 6, 8, 9], [4, 5], [0, 1, 2, 3, 6, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0074


open D0074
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
end Bench.D0074
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0081
namespace D0081
noncomputable def patch : Patch := ⟨10, 9, [(0, 1), (0, 9), (0, 11), (1, 2), (1, 11), (1, 13), (2, 3), (2, 13), (3, 4), (3, 12), (3, 13), (3, 15), (4, 5), (4, 14), (4, 15), (5, 6), (5, 14), (6, 7), (6, 10), (6, 14), (7, 8), (7, 10), (7, 12), (7, 17), (8, 9), (8, 16), (8, 17), (9, 11), (9, 16), (10, 12), (10, 14), (10, 15), (11, 13), (11, 16), (11, 18), (12, 13), (12, 15), (12, 17), (12, 18), (13, 18), (14, 15), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [27, 28, 33], [[27, 28, 33]]⟩,
  ⟨[], 1, [34, 42], [[33, 34, 42]]⟩,
  ⟨[], 1, [41, 43], [[41, 42, 43]]⟩,
  ⟨[(1, 4)], 2, [24, 26], [[24, 25, 28], [25, 26, 41]]⟩,
  ⟨[], 1, [20, 23], [[20, 23, 26]]⟩,
  ⟨[(1, 4)], 2, [22, 38], [[22, 23, 37], [37, 38, 43]]⟩,
  ⟨[(2, 4)], 2, [32, 35], [[35, 38, 39], [32, 34, 39]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 35]]⟩,
  ⟨[(5, 6)], 1, [11, 36], [[9, 11, 36]]⟩,
  ⟨[(2, 6)], 2, [21, 31], [[29, 31, 36], [21, 22, 29]]⟩,
  ⟨[(0, 7)], 1, [2], [[1, 2, 27]]⟩,
  ⟨[(4, 6)], 2, [0, 5], [[4, 5, 32], [0, 2, 4]]⟩,
  ⟨[(5, 6)], 2, [3, 6], [[6, 7, 10], [3, 5, 7]]⟩,
  ⟨[(0, 7)], 1, [30, 40], [[30, 31, 40]]⟩,
  ⟨[(4, 8)], 2, [17, 19], [[18, 19, 30], [17, 18, 21]]⟩,
  ⟨[(2, 7), (4, 8)], 2, [8, 13], [[13, 14, 40], [8, 11, 14]]⟩,
  ⟨[(4, 7)], 2, [12, 15], [[15, 16, 19], [12, 13, 16]]⟩,
  ⟨[(0, 5), (1, 6), (2, 5), (3, 4), (4, 7), (5, 8), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[299337, 4, 585, 33, 8521, 2121, 34771273, 8556873, 17179869188],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [10], [], [], [8], [], [], [7, 8], [], [], [], [3], [], [1], [], [], [0, 1], [], [5], [0, 1, 2, 3, 4, 5, 6, 12, 13, 14], [], [], [], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [21], [0, 1, 2, 3, 4, 6, 12, 14], [0, 1, 4], [0, 1, 2, 3, 4, 6], [9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24], [], [7, 8, 15], [14], [0, 1, 2, 3, 4, 5, 6, 12, 13, 14, 18], [7, 8, 9, 10, 15, 16, 17], [9, 10, 17], [2, 3], [20, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0081


open D0081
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
end Bench.D0081
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0086
namespace D0086
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 12), (1, 2), (1, 10), (1, 12), (2, 3), (2, 10), (3, 4), (3, 10), (3, 13), (4, 5), (4, 13), (5, 6), (5, 11), (5, 13), (6, 7), (6, 11), (7, 8), (7, 11), (7, 15), (8, 9), (8, 14), (8, 15), (9, 12), (9, 14), (10, 12), (10, 13), (10, 16), (11, 13), (11, 15), (12, 14), (12, 16), (13, 15), (13, 16), (14, 15), (14, 16), (15, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 24], [[1, 2, 24]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 26], [[4, 5, 26]]⟩,
  ⟨[], 1, [28, 32], [[26, 28, 32]]⟩,
  ⟨[(0, 3)], 2, [25, 36], [[31, 32, 36], [24, 25, 31]]⟩,
  ⟨[], 1, [35, 37], [[35, 36, 37]]⟩,
  ⟨[(0, 4)], 2, [27, 33], [[33, 34, 37], [27, 28, 34]]⟩,
  ⟨[(0, 4), (3, 5)], 2, [21, 23], [[21, 22, 25], [22, 23, 35]]⟩,
  ⟨[], 1, [18, 20], [[18, 20, 23]]⟩,
  ⟨[(3, 5)], 2, [19, 29], [[19, 20, 30], [29, 30, 33]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 29]]⟩,
  ⟨[(5, 7)], 2, [13, 16], [[16, 17, 19], [13, 14, 17]]⟩,
  ⟨[(5, 7)], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(0, 7)], 2, [8, 9], [[8, 10, 12], [9, 10, 27]]⟩,
  ⟨[(2, 7)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 1), (1, 7), (2, 8), (3, 8), (4, 7), (5, 6), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 18761, 4, 1097, 4532553, 1124681, 268435473],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [], [20], [], [0], [], [0, 1], [], [], [2], [], [], [2, 4], [], [6], [], [5, 6], [], [], [], [10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [11], [19, 20], [0, 1, 3], [], [2, 4, 7], [5, 6, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20], [18, 19, 20], [2, 4, 5, 6, 7, 8, 9], [0, 1, 3, 14], [10, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0086


open D0086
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
end Bench.D0086
end
