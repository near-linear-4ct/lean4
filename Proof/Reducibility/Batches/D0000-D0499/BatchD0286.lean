import Wide11x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D0286
namespace D0286
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 11), (1, 14), (1, 16), (1, 18), (2, 3), (2, 13), (2, 14), (3, 4), (3, 13), (4, 5), (4, 12), (4, 13), (5, 6), (5, 12), (6, 7), (6, 12), (6, 17), (7, 8), (7, 17), (8, 9), (8, 15), (8, 17), (9, 10), (9, 15), (10, 15), (10, 18), (11, 12), (11, 14), (11, 16), (11, 17), (12, 13), (12, 14), (12, 17), (13, 14), (15, 16), (15, 17), (15, 18), (16, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[], 1, [28, 40], [[28, 29, 40]]⟩,
  ⟨[], 1, [38, 42], [[38, 40, 42]]⟩,
  ⟨[(0, 2)], 2, [0, 6], [[6, 7, 42], [0, 2, 7]]⟩,
  ⟨[], 1, [4, 32], [[4, 6, 32]]⟩,
  ⟨[(0, 3)], 2, [33, 39], [[32, 33, 41], [38, 39, 41]]⟩,
  ⟨[(3, 4)], 1, [30, 36], [[30, 33, 36]]⟩,
  ⟨[(0, 5)], 2, [5, 35], [[30, 31, 35], [4, 5, 31]]⟩,
  ⟨[(4, 5)], 1, [3, 10], [[3, 5, 10]]⟩,
  ⟨[(4, 5)], 2, [9, 34], [[34, 35, 37], [9, 10, 37]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 34]]⟩,
  ⟨[(5, 6)], 2, [8, 11], [[11, 12, 15], [8, 9, 12]]⟩,
  ⟨[(1, 7)], 1, [26, 27], [[26, 27, 28]]⟩,
  ⟨[(3, 7)], 2, [23, 25], [[23, 24, 27], [24, 25, 39]]⟩,
  ⟨[(0, 8)], 1, [19, 20], [[19, 20, 36]]⟩,
  ⟨[(5, 9)], 2, [13, 16], [[13, 14, 17], [16, 17, 19]]⟩,
  ⟨[(0, 8), (5, 9)], 2, [18, 21], [[18, 20, 22], [21, 22, 25]]⟩,
  ⟨[(0, 2), (1, 4), (2, 6), (3, 4), (4, 6), (6, 8), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 18697, 521, 33, 19212553, 65, 1124617, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [], [], [21], [], [], [13], [], [9], [], [], [8, 9], [], [2], [], [2, 3], [], [], [0], [], [], [0, 1], [], [5], [5, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [8, 9, 10, 11, 12, 13, 14, 15], [15], [19], [2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16], [8, 9, 10], [8, 9, 10, 11, 12, 13], [2, 3, 4], [12, 13], [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [0, 1, 6], [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19], [20, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0286


open D0286
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0286
namespace Bench.D0287
namespace D0287
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 13), (1, 17), (2, 3), (2, 12), (2, 13), (3, 4), (3, 12), (4, 5), (4, 11), (4, 12), (5, 6), (5, 11), (6, 7), (6, 11), (6, 14), (7, 8), (7, 14), (7, 18), (8, 9), (8, 18), (9, 10), (9, 15), (9, 16), (9, 18), (10, 15), (10, 17), (11, 12), (11, 14), (12, 13), (12, 14), (13, 14), (13, 15), (13, 16), (13, 17), (14, 16), (14, 18), (15, 16), (15, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 36, 40], [[35, 36, 40]]⟩,
  ⟨[(1, 2)], 1, [34, 38], [[34, 36, 38]]⟩,
  ⟨[(1, 3)], 1, [25, 26], [[25, 26, 40]]⟩,
  ⟨[(1, 3)], 2, [27, 39], [[26, 27, 42], [38, 39, 42]]⟩,
  ⟨[(0, 4)], 1, [37, 41], [[35, 37, 41]]⟩,
  ⟨[(1, 4)], 2, [24, 29], [[28, 29, 41], [24, 25, 28]]⟩,
  ⟨[(1, 5)], 1, [4, 5], [[4, 5, 37]]⟩,
  ⟨[(5, 6)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(2, 6)], 2, [7, 33], [[7, 8, 32], [32, 33, 34]]⟩,
  ⟨[(1, 7)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(5, 6)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(1, 6)], 1, [30, 31], [[30, 31, 33]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 31]]⟩,
  ⟨[(0, 7)], 2, [16, 21], [[20, 21, 39], [16, 18, 20]]⟩,
  ⟨[(3, 7)], 2, [19, 22], [[22, 23, 27], [19, 21, 23]]⟩,
  ⟨[(0, 8)], 1, [14, 15], [[14, 15, 17]]⟩,
  ⟨[(6, 8)], 2, [11, 13], [[11, 12, 15], [12, 13, 30]]⟩,
  ⟨[(5, 8)], 2, [6, 9], [[6, 7, 10], [9, 10, 13]]⟩,
  ⟨[(0, 1), (1, 2), (2, 8), (3, 9), (4, 5), (5, 6), (6, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 137, 17, 281161, 38357577, 71912009, 4, 2181705],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [11], [], [], [15], [], [0], [], [], [0, 1], [], [2], [], [2, 4], [], [], [8], [], [], [6], [], [], [], [5, 6], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 3], [2, 4, 9], [13, 15], [0, 1, 2, 3, 4, 9, 10], [0, 1, 2, 3, 4, 9, 10, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 20, 21, 23], [11, 16], [5, 6, 7, 8, 20, 21], [7, 8], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24], [5, 6, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0287


open D0287
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0287
namespace Bench.D0288
namespace D0288
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 11), (1, 16), (1, 17), (2, 3), (2, 16), (2, 18), (3, 4), (3, 18), (4, 5), (4, 12), (4, 14), (4, 18), (5, 6), (5, 14), (6, 7), (6, 13), (6, 14), (7, 8), (7, 13), (8, 9), (8, 13), (8, 15), (9, 10), (9, 15), (10, 15), (10, 17), (11, 12), (11, 15), (11, 16), (11, 17), (12, 13), (12, 14), (12, 15), (12, 16), (12, 18), (13, 14), (13, 15), (15, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 5, 32], [[4, 5, 32]]⟩,
  ⟨[(0, 2)], 1, [6, 33], [[4, 6, 33]]⟩,
  ⟨[(0, 3)], 1, [30, 37], [[30, 32, 37]]⟩,
  ⟨[(0, 4)], 2, [36, 41], [[31, 33, 41], [30, 31, 36]]⟩,
  ⟨[], 1, [28, 29], [[28, 29, 41]]⟩,
  ⟨[], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(2, 4)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(1, 4)], 1, [3, 8], [[3, 5, 8]]⟩,
  ⟨[(0, 4)], 2, [9, 38], [[8, 9, 42], [37, 38, 42]]⟩,
  ⟨[(4, 5)], 1, [7, 11], [[7, 9, 11]]⟩,
  ⟨[(4, 5)], 2, [10, 13], [[13, 15, 38], [10, 11, 15]]⟩,
  ⟨[], 1, [14, 35], [[13, 14, 35]]⟩,
  ⟨[(3, 6)], 2, [39, 40], [[34, 36, 40], [34, 35, 39]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 40]]⟩,
  ⟨[(2, 7)], 2, [23, 26], [[23, 25, 27], [26, 27, 28]]⟩,
  ⟨[(2, 8)], 1, [21, 22], [[21, 22, 24]]⟩,
  ⟨[(6, 8)], 2, [18, 20], [[19, 20, 39], [18, 19, 22]]⟩,
  ⟨[(3, 8)], 2, [12, 16], [[16, 17, 20], [12, 14, 17]]⟩,
  ⟨[(0, 1), (2, 4), (3, 5), (4, 8), (5, 9), (6, 9), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 9353, 595081, 17545, 35984521, 33, 4, 521],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [], [17], [], [16], [], [], [13], [], [], [], [12, 13], [], [1], [], [], [0, 1], [], [3], [], [3, 4], [], [], [5], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24], [11, 12, 13, 14, 15, 16, 22, 24], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 21, 22, 24], [24], [17, 23], [0, 1, 2, 9, 10], [10], [0, 1, 2, 3, 4, 7, 8, 9, 10], [11, 12, 13, 14, 15, 16], [11, 12, 13], [0, 1, 2], [3, 4, 7], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24], [14, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0288


open D0288
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0288
namespace Bench.D0290
namespace D0290
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 15), (1, 2), (1, 11), (1, 15), (2, 3), (2, 11), (3, 4), (3, 11), (3, 13), (4, 5), (4, 13), (5, 6), (5, 12), (5, 13), (5, 14), (6, 7), (6, 12), (7, 8), (7, 12), (7, 18), (8, 9), (8, 17), (8, 18), (9, 10), (9, 17), (10, 15), (10, 16), (10, 17), (11, 13), (11, 14), (11, 15), (11, 16), (12, 14), (12, 16), (12, 18), (13, 14), (14, 16), (15, 16), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [40, 41, 42], [[40, 41, 42]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 42]]⟩,
  ⟨[], 1, [19, 21], [[19, 21, 24]]⟩,
  ⟨[(1, 3)], 2, [20, 35], [[35, 36, 41], [20, 21, 36]]⟩,
  ⟨[(0, 4)], 1, [28, 29], [[28, 29, 40]]⟩,
  ⟨[(2, 4)], 2, [22, 25], [[25, 26, 29], [22, 23, 26]]⟩,
  ⟨[(2, 5)], 1, [27, 39], [[27, 28, 39]]⟩,
  ⟨[(5, 6)], 1, [2], [[1, 2, 27]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(5, 6)], 2, [4, 33], [[32, 33, 39], [4, 5, 32]]⟩,
  ⟨[(0, 6)], 2, [31, 34], [[31, 33, 38], [34, 35, 38]]⟩,
  ⟨[(3, 7)], 1, [17, 18], [[17, 18, 20]]⟩,
  ⟨[(3, 7)], 2, [13, 16], [[14, 16, 34], [13, 14, 18]]⟩,
  ⟨[(6, 7)], 2, [15, 30], [[30, 31, 37], [15, 16, 37]]⟩,
  ⟨[(7, 8)], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(7, 8)], 2, [8, 9], [[8, 10, 12], [9, 10, 30]]⟩,
  ⟨[(0, 8)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(0, 5), (1, 8), (2, 9), (3, 5), (4, 7), (5, 6), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 18761, 1097, 67913, 4, 306850121, 9054537, 2238793],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [14], [], [1], [], [0, 1], [], [], [2], [], [], [2, 4], [], [], [8], [], [8, 9], [], [], [], [22], [], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [17, 18], [0, 1, 3], [0, 1, 2, 3, 4, 5, 6], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 18, 19, 20, 21, 22, 23, 24], [7], [8, 9, 17, 18, 19, 20, 21, 22, 23, 24], [8, 9, 21], [2, 4, 6], [7, 8, 9, 11, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24], [17, 18, 19], [17, 18, 19, 22, 23, 24], [22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0290


open D0290
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0290
namespace Bench.D0292
namespace D0292
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 16), (1, 2), (1, 15), (1, 16), (2, 3), (2, 12), (2, 15), (2, 18), (3, 4), (3, 18), (4, 5), (4, 13), (4, 18), (5, 6), (5, 13), (5, 14), (6, 7), (6, 14), (7, 8), (7, 11), (7, 14), (8, 9), (8, 11), (9, 10), (9, 11), (9, 17), (10, 16), (10, 17), (11, 14), (11, 17), (12, 13), (12, 14), (12, 15), (12, 17), (12, 18), (13, 14), (13, 18), (14, 17), (15, 16), (15, 17), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [13, 14, 38], [[13, 14, 38]]⟩,
  ⟨[(1, 2)], 1, [10, 11], [[10, 11, 14]]⟩,
  ⟨[(1, 3)], 1, [32, 36], [[32, 36, 38]]⟩,
  ⟨[(1, 3)], 2, [6, 7], [[6, 9, 11], [7, 9, 36]]⟩,
  ⟨[], 1, [8, 34], [[7, 8, 34]]⟩,
  ⟨[(4, 5)], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[], 1, [5, 40], [[4, 5, 40]]⟩,
  ⟨[(4, 6)], 2, [35, 42], [[34, 35, 41], [40, 41, 42]]⟩,
  ⟨[(1, 7)], 2, [37, 39], [[33, 35, 39], [32, 33, 37]]⟩,
  ⟨[(4, 7)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [28], [[1, 2, 28]]⟩,
  ⟨[(1, 7)], 2, [29], [[28, 29, 42]]⟩,
  ⟨[(0, 7)], 2, [12, 17], [[16, 17, 37], [12, 13, 16]]⟩,
  ⟨[(4, 7)], 1, [30, 31], [[30, 31, 39]]⟩,
  ⟨[(0, 7)], 2, [25, 26], [[26, 27, 31], [25, 27, 29]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 26]]⟩,
  ⟨[(0, 8)], 2, [20, 22], [[20, 21, 24], [21, 22, 30]]⟩,
  ⟨[(4, 8)], 2, [15, 18], [[18, 19, 22], [15, 17, 19]]⟩,
  ⟨[(0, 1), (1, 5), (2, 3), (4, 6), (5, 8), (6, 9), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2397257, 137, 9289, 136265, 17, 4, 143955017, 521],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [12], [], [], [18], [], [], [20], [], [], [20, 23], [], [9], [], [], [1], [], [], [0, 1], [], [2], [], [2, 4], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [6], [0, 1, 3], [2, 4, 5], [20, 21, 22, 23, 24], [8, 9, 14, 20, 21, 22, 23, 24], [18, 19], [0, 1, 2, 3, 4, 5, 7, 8, 9, 13, 14, 20, 21, 22, 23, 24], [21], [8, 9], [20, 23, 24], [0, 1, 2, 3, 4, 5, 7], [12, 17], [0, 1, 2, 3, 4, 5, 7, 8, 9, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0292


open D0292
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0292
namespace Bench.D0294
namespace D0294
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 16), (3, 4), (3, 15), (3, 16), (4, 5), (4, 15), (5, 6), (5, 15), (5, 17), (6, 7), (6, 11), (6, 12), (6, 17), (7, 8), (7, 11), (7, 14), (8, 9), (8, 14), (9, 10), (9, 13), (9, 14), (10, 13), (10, 18), (11, 12), (11, 13), (11, 14), (11, 18), (12, 16), (12, 17), (12, 18), (13, 14), (13, 18), (15, 16), (15, 17), (16, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [30, 33, 36], [[30, 33, 36]]⟩,
  ⟨[(0, 2)], 1, [17, 18], [[17, 18, 30]]⟩,
  ⟨[(2, 3)], 1, [16, 21], [[16, 17, 21]]⟩,
  ⟨[], 1, [22, 32], [[21, 22, 32]]⟩,
  ⟨[(1, 4)], 2, [37, 38], [[31, 33, 38], [31, 32, 37]]⟩,
  ⟨[(0, 5)], 1, [34, 42], [[34, 36, 42]]⟩,
  ⟨[(2, 6)], 2, [19, 41], [[34, 35, 41], [18, 19, 35]]⟩,
  ⟨[(4, 6)], 1, [26, 27], [[26, 27, 37]]⟩,
  ⟨[(0, 7)], 2, [25, 29], [[25, 26, 28], [28, 29, 38]]⟩,
  ⟨[(0, 6), (1, 7)], 2, [20, 23], [[20, 22, 24], [23, 24, 27]]⟩,
  ⟨[(1, 7)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(2, 6)], 2, [0, 4], [[0, 2, 5], [4, 5, 42]]⟩,
  ⟨[(4, 7)], 1, [39, 40], [[39, 40, 41]]⟩,
  ⟨[(5, 7)], 2, [13, 14], [[14, 15, 40], [13, 15, 19]]⟩,
  ⟨[(4, 8)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(5, 8)], 2, [6, 9], [[9, 10, 39], [6, 7, 10]]⟩,
  ⟨[(4, 8)], 2, [8, 11], [[8, 9, 12], [11, 12, 14]]⟩,
  ⟨[(0, 6), (1, 5), (2, 4), (3, 8), (4, 9), (5, 7), (6, 8), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[141641, 272713, 76622153, 4270409, 585, 17, 35145, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [8], [], [4], [], [], [3, 4], [], [0], [], [0, 1], [], [], [], [], [6], [], [22], [], [], [11], [], [], [11, 12], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [23], [11, 12, 15, 20, 21, 22], [21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 18, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 16, 17], [6, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 18], [11, 12, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [2, 3, 4], [0, 1, 5], [0, 1, 2, 3, 4, 5, 7], [8, 9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0294


open D0294
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0294
namespace Bench.D0296
namespace D0296
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 15), (1, 18), (2, 3), (2, 13), (2, 15), (3, 4), (3, 13), (4, 5), (4, 11), (4, 13), (5, 6), (5, 11), (6, 7), (6, 11), (6, 14), (7, 8), (7, 14), (7, 16), (7, 17), (8, 9), (8, 12), (8, 17), (9, 10), (9, 12), (10, 12), (10, 18), (11, 13), (11, 14), (12, 15), (12, 17), (12, 18), (13, 14), (13, 15), (13, 16), (14, 16), (15, 16), (15, 17), (15, 18), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [39, 40, 42], [[39, 40, 42]]⟩,
  ⟨[(0, 2)], 1, [36, 37], [[36, 37, 39]]⟩,
  ⟨[], 1, [35, 38], [[35, 37, 38]]⟩,
  ⟨[(0, 3)], 2, [20, 22], [[21, 22, 42], [20, 21, 38]]⟩,
  ⟨[], 1, [19, 25], [[19, 22, 25]]⟩,
  ⟨[(1, 4)], 2, [24, 32], [[24, 25, 33], [32, 33, 40]]⟩,
  ⟨[], 1, [34, 41], [[32, 34, 41]]⟩,
  ⟨[(5, 6)], 1, [28, 29], [[28, 29, 34]]⟩,
  ⟨[(4, 7)], 2, [23, 26], [[26, 27, 28], [23, 24, 27]]⟩,
  ⟨[(2, 7)], 1, [7, 8], [[7, 8, 36]]⟩,
  ⟨[(5, 7)], 2, [3, 5], [[3, 4, 8], [4, 5, 41]]⟩,
  ⟨[(4, 8)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(4, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(3, 7)], 1, [16, 18], [[16, 18, 20]]⟩,
  ⟨[(0, 7)], 2, [17, 30], [[30, 31, 35], [17, 18, 31]]⟩,
  ⟨[(5, 8)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(5, 8)], 2, [9, 12], [[9, 10, 13], [12, 13, 30]]⟩,
  ⟨[(7, 8)], 2, [11, 14], [[14, 15, 17], [11, 12, 15]]⟩,
  ⟨[(0, 3), (1, 4), (2, 5), (3, 7), (4, 8), (5, 9), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 17386057, 137, 281161, 17, 2181705, 4278857, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [8], [], [], [10], [], [4], [], [], [2, 4], [], [1], [], [0, 1], [], [], [7], [], [], [], [], [19], [], [14], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [2, 3, 4], [0, 1, 6], [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 17, 18, 19, 20, 21, 22, 23, 24], [17, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6], [10, 12], [0, 1, 2, 3, 4, 5, 6, 7, 21, 22], [7, 21], [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 20, 21, 22, 23, 24], [8, 11], [20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0296


open D0296
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0296
namespace Bench.D0297
namespace D0297
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 13), (2, 17), (3, 4), (3, 13), (4, 5), (4, 11), (4, 13), (5, 6), (5, 11), (5, 14), (6, 7), (6, 14), (7, 8), (7, 12), (7, 14), (8, 9), (8, 12), (8, 15), (8, 16), (9, 10), (9, 15), (10, 15), (10, 18), (11, 12), (11, 13), (11, 14), (11, 16), (11, 17), (12, 14), (12, 16), (13, 17), (15, 16), (15, 17), (15, 18), (16, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 41], [[33, 34, 41]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 41]]⟩,
  ⟨[(0, 3)], 1, [30, 36], [[30, 33, 36]]⟩,
  ⟨[(2, 3)], 2, [23, 24], [[23, 25, 36], [24, 25, 38]]⟩,
  ⟨[(0, 4)], 1, [40, 42], [[39, 40, 42]]⟩,
  ⟨[(4, 5)], 1, [28, 29], [[28, 29, 40]]⟩,
  ⟨[(0, 6)], 2, [22, 26], [[26, 27, 28], [22, 24, 27]]⟩,
  ⟨[(4, 6)], 1, [4, 5], [[4, 5, 42]]⟩,
  ⟨[(6, 7)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(1, 7)], 2, [7, 31], [[7, 8, 37], [31, 34, 37]]⟩,
  ⟨[(0, 8)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(6, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(3, 7)], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[(2, 7)], 2, [21, 32], [[30, 32, 35], [20, 21, 35]]⟩,
  ⟨[(0, 8)], 1, [12, 13], [[12, 13, 31]]⟩,
  ⟨[(6, 8)], 2, [6, 9], [[9, 10, 13], [6, 7, 10]]⟩,
  ⟨[(0, 8), (6, 9)], 2, [11, 16], [[15, 16, 32], [11, 12, 15]]⟩,
  ⟨[(7, 8)], 2, [14, 17], [[17, 18, 21], [14, 16, 18]]⟩,
  ⟨[(0, 3), (2, 3), (3, 6), (4, 7), (5, 8), (6, 9), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 1198665, 137, 68169, 17451593, 34228809, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [10], [], [], [14], [], [5], [], [], [4, 5], [], [3], [], [], [1], [], [], [0, 1], [], [9], [], [], [], [17], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 7, 8], [4, 5, 6], [2, 3], [0, 1, 2, 3, 7, 8, 9, 20, 22], [4, 5, 6, 12, 13, 14], [0, 1, 8], [9, 20], [12, 14], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 20, 22, 24], [10, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0297


open D0297
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0297
noncomputable def D0286seed1_0 := weave 16 Bench.D0286.init Bench.D0287.init
noncomputable def D0286seed1_1 := weave 16 Bench.D0288.init Bench.D0290.init
noncomputable def D0286seed1_2 := weave 16 Bench.D0292.init Bench.D0294.init
noncomputable def D0286seed1_3 := weave 16 Bench.D0296.init Bench.D0297.init
noncomputable def D0286seed2_0 := weave 17 D0286seed1_0 D0286seed1_1
noncomputable def D0286seed2_1 := weave 17 D0286seed1_2 D0286seed1_3
noncomputable def D0286seed3_0 := weave 18 D0286seed2_0 D0286seed2_1
theorem D0286v0 : Verified Wide11x3.dims Wide11x3.wires D0286seed3_0 0 D0286seed3_0 := start _ _ _
theorem D0286ck7 : checkChunk Wide11x3.dims Wide11x3.wires (validMask Wide11x3.dims) 7 D0286seed3_0 = true := by decide +kernel
theorem D0286v7 : Verified Wide11x3.dims Wide11x3.wires D0286seed3_0 7 (validMask Wide11x3.dims) := chunk_verified (n:=7) Wide11x3.good Wide11x3.perm D0286v0 D0286ck7
theorem D0286split3_0 : Full Wide11x2.dims Wide11x2.wires D0286seed2_0 7 ∧ Full Wide11x2.dims Wide11x2.wires D0286seed2_1 7 :=
  split_batch (n:=18) Wide11x2.good Wide11x3.good Wide11x3.mapped rfl D0286v7
theorem D0286split2_0 : Full Wide11x1.dims Wide11x1.wires D0286seed1_0 7 ∧ Full Wide11x1.dims Wide11x1.wires D0286seed1_1 7 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0286split3_0.1
theorem D0286split2_1 : Full Wide11x1.dims Wide11x1.wires D0286seed1_2 7 ∧ Full Wide11x1.dims Wide11x1.wires D0286seed1_3 7 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0286split3_0.2
theorem D0286split1_0 : Full gs net Bench.D0286.init 7 ∧ Full gs net Bench.D0287.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0286split2_0.1
theorem D0286split1_1 : Full gs net Bench.D0288.init 7 ∧ Full gs net Bench.D0290.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0286split2_0.2
theorem D0286split1_2 : Full gs net Bench.D0292.init 7 ∧ Full gs net Bench.D0294.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0286split2_1.1
theorem D0286split1_3 : Full gs net Bench.D0296.init 7 ∧ Full gs net Bench.D0297.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0286split2_1.2
theorem Bench.D0286.result : Certified Bench.D0286.D0286.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0286.program_ok routing D0286split1_0.1
#print axioms Bench.D0286.result
theorem Bench.D0287.result : Certified Bench.D0287.D0287.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0287.program_ok routing D0286split1_0.2
#print axioms Bench.D0287.result
theorem Bench.D0288.result : Certified Bench.D0288.D0288.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0288.program_ok routing D0286split1_1.1
#print axioms Bench.D0288.result
theorem Bench.D0290.result : Certified Bench.D0290.D0290.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0290.program_ok routing D0286split1_1.2
#print axioms Bench.D0290.result
theorem Bench.D0292.result : Certified Bench.D0292.D0292.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0292.program_ok routing D0286split1_2.1
#print axioms Bench.D0292.result
theorem Bench.D0294.result : Certified Bench.D0294.D0294.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0294.program_ok routing D0286split1_2.2
#print axioms Bench.D0294.result
theorem Bench.D0296.result : Certified Bench.D0296.D0296.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0296.program_ok routing D0286split1_3.1
#print axioms Bench.D0296.result
theorem Bench.D0297.result : Certified Bench.D0297.D0297.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0297.program_ok routing D0286split1_3.2
#print axioms Bench.D0297.result
