import Routes11
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D2926
namespace D2926
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 14), (1, 17), (2, 3), (2, 14), (3, 4), (3, 11), (3, 14), (4, 5), (4, 11), (5, 6), (5, 11), (5, 15), (6, 7), (6, 15), (7, 8), (7, 15), (7, 18), (8, 9), (8, 18), (9, 10), (9, 16), (9, 18), (10, 16), (10, 17), (11, 12), (11, 13), (11, 14), (11, 15), (12, 13), (12, 15), (12, 16), (12, 18), (13, 14), (13, 16), (13, 17), (14, 17), (15, 18), (16, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [37, 38, 41], [[37, 38, 41]]⟩,
  ⟨[(0, 2)], 1, [32, 34], [[32, 34, 37]]⟩,
  ⟨[(2, 3)], 1, [28, 29], [[28, 29, 32]]⟩,
  ⟨[(1, 3)], 2, [30, 39], [[29, 30, 36], [36, 38, 39]]⟩,
  ⟨[(1, 4)], 1, [31, 33], [[28, 31, 33]]⟩,
  ⟨[(2, 4)], 2, [40, 42], [[33, 35, 40], [34, 35, 42]]⟩,
  ⟨[(0, 5)], 1, [26, 27], [[26, 27, 41]]⟩,
  ⟨[], 1, [2], [[1, 2, 27]]⟩,
  ⟨[(1, 5)], 2, [0, 4], [[0, 2, 5], [4, 5, 39]]⟩,
  ⟨[(0, 5), (1, 6)], 2, [23, 25], [[24, 25, 42], [23, 24, 26]]⟩,
  ⟨[(3, 6)], 1, [9, 10], [[9, 10, 30]]⟩,
  ⟨[(1, 6)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(4, 7)], 1, [19, 20], [[19, 20, 40]]⟩,
  ⟨[(3, 7)], 2, [18, 21], [[18, 20, 22], [21, 22, 25]]⟩,
  ⟨[(3, 8)], 1, [16, 17], [[16, 17, 19]]⟩,
  ⟨[(2, 8)], 2, [13, 14], [[13, 15, 17], [14, 15, 31]]⟩,
  ⟨[(1, 8)], 2, [8, 11], [[11, 12, 14], [8, 9, 12]]⟩,
  ⟨[(1, 6), (2, 4), (3, 8), (4, 9), (5, 6), (6, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 268436041, 536871497, 17, 35145, 19212617, 4, 1124681],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [13], [], [9], [], [], [8, 9], [], [1], [], [0, 1], [], [], [2], [], [2, 4], [], [], [5], [], [], [5, 6], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [8, 9, 10], [0, 1, 3], [22], [0, 1, 3, 19], [0, 1, 2, 3, 4, 5, 6, 7, 11, 17, 18, 19], [0, 1, 2, 3, 4, 7, 17, 19], [8, 9, 10, 20], [0, 1, 2, 3, 4, 5, 6, 7, 11, 17, 18, 19, 22, 23], [8, 9, 10, 13, 14, 20, 21], [13, 14], [2, 4, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24], [5, 6, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2926


open D2926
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
end Bench.D2926
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D7238
namespace D7238
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 11), (1, 17), (2, 3), (2, 11), (3, 4), (3, 11), (3, 12), (4, 5), (4, 12), (5, 6), (5, 12), (5, 13), (6, 7), (6, 13), (6, 14), (7, 8), (7, 14), (7, 15), (7, 18), (8, 9), (8, 18), (9, 10), (9, 16), (9, 18), (10, 16), (10, 17), (11, 12), (11, 13), (11, 14), (11, 15), (11, 16), (11, 17), (12, 13), (13, 14), (14, 15), (15, 16), (15, 18), (16, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 35], [[4, 5, 35]]⟩,
  ⟨[(0, 2)], 2, [28, 34], [[28, 29, 41], [34, 35, 41]]⟩,
  ⟨[], 1, [33, 39], [[33, 34, 39]]⟩,
  ⟨[], 1, [40, 42], [[39, 40, 42]]⟩,
  ⟨[(4, 5)], 1, [21, 22], [[21, 22, 40]]⟩,
  ⟨[(3, 6)], 2, [20, 32], [[20, 21, 38], [32, 33, 38]]⟩,
  ⟨[(2, 5), (4, 6)], 2, [25, 27], [[26, 27, 42], [25, 26, 28]]⟩,
  ⟨[(4, 6)], 1, [31, 37], [[31, 32, 37]]⟩,
  ⟨[(2, 6)], 2, [16, 17], [[17, 18, 37], [16, 18, 20]]⟩,
  ⟨[(3, 6), (4, 7)], 2, [19, 23], [[19, 22, 24], [23, 24, 27]]⟩,
  ⟨[(2, 7)], 1, [30, 36], [[30, 31, 36]]⟩,
  ⟨[(4, 7)], 2, [13, 14], [[14, 15, 36], [13, 15, 17]]⟩,
  ⟨[(4, 8)], 1, [9, 10], [[9, 10, 30]]⟩,
  ⟨[(4, 8)], 2, [8, 11], [[8, 10, 12], [11, 12, 14]]⟩,
  ⟨[(0, 8), (4, 9)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(0, 1), (1, 8), (2, 9), (3, 8), (5, 7), (6, 8), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 1097, 35145, 272713, 2173257, 76097865, 4, 4270409],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [23], [], [1], [], [0, 1], [], [], [2], [], [2, 3], [], [], [6], [], [], [11], [], [], [], [8], [], [], [8, 9], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 4], [0, 1, 2, 3, 4, 5, 7], [0, 1, 2, 3, 4, 5, 6, 7, 10, 12], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19], [22, 23], [2, 3, 5], [6, 10], [11, 15], [8, 9, 13, 17, 18], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23], [8, 9, 13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7238


open D7238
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
end Bench.D7238
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D7237
namespace D7237
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 11), (0, 12), (0, 18), (1, 2), (1, 12), (2, 3), (2, 12), (2, 13), (3, 4), (3, 13), (3, 14), (4, 5), (4, 14), (4, 15), (5, 6), (5, 15), (5, 16), (6, 7), (6, 16), (7, 8), (7, 11), (7, 16), (7, 17), (8, 9), (8, 17), (8, 19), (9, 10), (9, 19), (10, 18), (10, 19), (11, 12), (11, 13), (11, 14), (11, 15), (11, 16), (11, 17), (11, 18), (12, 13), (13, 14), (14, 15), (15, 16), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 30], [[1, 4, 30]]⟩,
  ⟨[], 1, [31, 45], [[30, 31, 45]]⟩,
  ⟨[], 1, [43, 44], [[43, 44, 45]]⟩,
  ⟨[(0, 3)], 2, [2, 37], [[37, 38, 43], [2, 4, 38]]⟩,
  ⟨[(1, 3)], 1, [28, 29], [[28, 29, 31]]⟩,
  ⟨[(0, 3)], 2, [25, 26], [[25, 27, 29], [26, 27, 44]]⟩,
  ⟨[(2, 4)], 1, [3, 32], [[2, 3, 32]]⟩,
  ⟨[], 1, [33, 39], [[32, 33, 39]]⟩,
  ⟨[], 1, [8, 9], [[8, 9, 39]]⟩,
  ⟨[], 1, [7, 11], [[7, 9, 11]]⟩,
  ⟨[(5, 7)], 2, [12, 34], [[11, 12, 40], [33, 34, 40]]⟩,
  ⟨[(1, 7), (2, 8)], 2, [21, 22], [[21, 24, 26], [22, 24, 37]]⟩,
  ⟨[(4, 7), (6, 8)], 2, [0, 5], [[0, 3, 6], [5, 6, 8]]⟩,
  ⟨[(1, 8)], 1, [10, 14], [[10, 12, 14]]⟩,
  ⟨[(2, 8)], 2, [15, 35], [[14, 15, 41], [34, 35, 41]]⟩,
  ⟨[(6, 8)], 2, [23, 42], [[35, 36, 42], [22, 23, 36]]⟩,
  ⟨[(6, 8)], 2, [13, 18], [[13, 15, 17], [17, 18, 42]]⟩,
  ⟨[(6, 8)], 2, [16, 19], [[16, 18, 20], [19, 20, 23]]⟩,
  ⟨[(0, 7), (2, 5), (3, 5), (4, 6), (5, 8), (6, 9), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 545, 4257, 33953, 271521, 17376417, 16, 136914081],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [], [9], [], [9, 10], [], [], [15], [], [], [8], [], [], [2], [], [], [0], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18], [0, 1], [], [], [11], [], [], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [19, 21], [18], [9, 10, 16, 17, 18], [9, 10, 13, 14, 15, 16, 17, 18], [6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18], [2, 3, 4, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18], [23], [9, 10, 16], [13, 15], [6, 8], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 22, 23], [11, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7237


open D7237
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
end Bench.D7237
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D5066
namespace D5066
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 17), (0, 18), (1, 2), (1, 18), (2, 3), (2, 15), (2, 16), (2, 18), (3, 4), (3, 15), (4, 5), (4, 11), (4, 12), (4, 15), (5, 6), (5, 12), (6, 7), (6, 12), (6, 13), (7, 8), (7, 13), (7, 14), (8, 9), (8, 14), (9, 10), (9, 11), (9, 14), (9, 17), (10, 17), (11, 12), (11, 13), (11, 14), (11, 15), (11, 16), (11, 17), (12, 13), (13, 14), (15, 16), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 5, 9], [[4, 5, 9]]⟩,
  ⟨[], 1, [8, 41], [[8, 9, 41]]⟩,
  ⟨[], 1, [40, 42], [[40, 41, 42]]⟩,
  ⟨[(1, 3)], 2, [0, 2], [[0, 3, 5], [2, 3, 42]]⟩,
  ⟨[(2, 4)], 1, [7, 39], [[7, 8, 39]]⟩,
  ⟨[(1, 4)], 2, [34, 36], [[34, 35, 39], [35, 36, 40]]⟩,
  ⟨[(2, 5)], 1, [30], [[1, 2, 30]]⟩,
  ⟨[(2, 4)], 2, [26, 27], [[26, 29, 30], [27, 29, 36]]⟩,
  ⟨[(2, 5)], 1, [13, 15], [[13, 15, 34]]⟩,
  ⟨[(5, 6)], 1, [14, 31], [[13, 14, 31]]⟩,
  ⟨[], 1, [32, 37], [[31, 32, 37]]⟩,
  ⟨[(2, 8)], 2, [28, 38], [[27, 28, 33], [32, 33, 38]]⟩,
  ⟨[(1, 7), (5, 8)], 2, [6, 10], [[10, 11, 15], [6, 7, 11]]⟩,
  ⟨[(2, 8)], 1, [19, 20], [[19, 20, 37]]⟩,
  ⟨[(6, 9)], 2, [12, 16], [[12, 14, 17], [16, 17, 19]]⟩,
  ⟨[(5, 8), (6, 9)], 2, [18, 23], [[18, 20, 22], [22, 23, 38]]⟩,
  ⟨[(1, 8)], 2, [21, 24], [[24, 25, 28], [21, 23, 25]]⟩,
  ⟨[(0, 3), (1, 3), (2, 7), (3, 7), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9297, 17489, 1119313, 8721489, 145, 273, 4, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [20], [], [], [], [20, 24], [], [8], [], [], [], [7, 8], [], [4], [], [4, 5], [], [], [2], [], [], [1], [], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24], [12], [4, 5, 6, 11, 12], [2, 3, 4, 5, 6, 10, 11, 12], [7, 8, 13], [7, 8, 13, 17, 19], [7, 8, 13, 17, 18, 19, 20, 21, 22, 23, 24], [4, 5, 6], [2, 3], [19], [20, 21, 22, 23, 24], [20, 23, 24], [21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5066


open D5066
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step10 : checkChunk gs net (validMask gs) 10 init = true := by decide +kernel
theorem v10 : Verified gs net init 10 (validMask gs) :=
  chunk_verified (n:=10) good perm v0 step10
theorem result : Certified patch 10 := DFlat.Cache.certify LocalDB.valid program_ok routing v10
#print axioms result
end Bench.D5066
end
