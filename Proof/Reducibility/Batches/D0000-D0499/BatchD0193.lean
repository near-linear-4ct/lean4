import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0193
namespace D0193
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 13), (1, 2), (1, 13), (1, 21), (2, 3), (2, 12), (2, 21), (3, 4), (3, 12), (3, 16), (3, 17), (4, 5), (4, 17), (5, 6), (5, 14), (5, 17), (6, 7), (6, 14), (7, 8), (7, 14), (7, 15), (8, 9), (8, 15), (9, 10), (9, 15), (9, 16), (9, 18), (9, 19), (10, 11), (10, 18), (11, 13), (11, 18), (12, 16), (12, 20), (12, 21), (13, 18), (13, 20), (13, 21), (14, 15), (14, 17), (14, 19), (15, 19), (16, 17), (16, 18), (16, 19), (16, 20), (17, 19), (18, 20), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [37, 38, 49], [[37, 38, 49]]⟩,
  ⟨[], 1, [45, 47], [[45, 47, 49]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 47]]⟩,
  ⟨[(1, 3)], 2, [36, 39], [[38, 39, 50], [35, 36, 50]]⟩,
  ⟨[(3, 4)], 1, [7, 8], [[7, 8, 36]]⟩,
  ⟨[(3, 4)], 2, [3, 4], [[4, 5, 39], [3, 5, 8]]⟩,
  ⟨[(0, 5)], 1, [32, 33], [[32, 33, 37]]⟩,
  ⟨[(5, 6)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(0, 5)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(1, 4), (3, 5)], 2, [6, 11], [[6, 7, 10], [10, 11, 34]]⟩,
  ⟨[], 1, [12, 44], [[11, 12, 44]]⟩,
  ⟨[], 1, [46, 48], [[44, 46, 48]]⟩,
  ⟨[], 1, [41, 42], [[41, 42, 48]]⟩,
  ⟨[], 1, [40, 43], [[40, 42, 43]]⟩,
  ⟨[(6, 8)], 2, [26, 27], [[27, 29, 46], [26, 29, 43]]⟩,
  ⟨[(2, 8)], 2, [28], [[27, 28, 45]]⟩,
  ⟨[(7, 8)], 1, [16, 17], [[16, 17, 41]]⟩,
  ⟨[(8, 9)], 1, [15, 19], [[15, 16, 19]]⟩,
  ⟨[(6, 9)], 2, [18, 22], [[18, 19, 21], [21, 22, 40]]⟩,
  ⟨[(2, 9)], 2, [20, 23], [[20, 22, 24], [23, 24, 26]]⟩,
  ⟨[(5, 9), (8, 10)], 2, [9, 13], [[9, 12, 14], [13, 14, 17]]⟩,
  ⟨[(0, 9), (7, 10)], 2, [25, 30], [[30, 31, 33], [25, 28, 31]]⟩,
  ⟨[(0, 3), (2, 4), (4, 7), (5, 6), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 4, 74313, 4497993, 2121, 4169, 278176329, 546611785, 34359738505, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [19], [], [], [], [23], [], [17], [], [], [], [2], [], [], [2, 3], [], [8], [], [6, 8], [], [], [4], [], [4, 5], [2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16], [], [], [], [1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1], [17, 18], [], [23, 24], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29], [19, 22, 23, 24, 25, 26], [19, 22], [6, 7, 8], [2, 3, 9], [4, 5, 6, 7, 8, 12, 13], [4, 5, 12], [16], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16], [17, 18, 27], [2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 27, 28], [23, 24, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0193


open D0193
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0193
namespace Bench.D0201
namespace D0201
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 16), (1, 17), (1, 19), (2, 3), (2, 16), (3, 4), (3, 15), (3, 16), (4, 5), (4, 15), (5, 6), (5, 12), (5, 15), (6, 7), (6, 12), (7, 8), (7, 12), (7, 14), (8, 9), (8, 14), (9, 10), (9, 13), (9, 14), (10, 11), (10, 13), (11, 13), (11, 19), (12, 14), (12, 15), (12, 18), (13, 14), (13, 17), (13, 18), (13, 19), (14, 18), (15, 16), (15, 18), (16, 17), (16, 18), (17, 18), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 37, 44], [[35, 37, 44]]⟩,
  ⟨[(0, 2)], 1, [36, 43], [[35, 36, 43]]⟩,
  ⟨[], 1, [41, 42], [[41, 42, 43]]⟩,
  ⟨[(0, 4)], 2, [4, 6], [[4, 5, 41], [5, 6, 44]]⟩,
  ⟨[(1, 4)], 1, [29, 30], [[29, 30, 37]]⟩,
  ⟨[], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(1, 4)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(0, 4)], 1, [39, 40], [[39, 40, 42]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 40]]⟩,
  ⟨[(5, 6)], 1, [15, 16], [[15, 16, 32]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 16]]⟩,
  ⟨[(4, 7)], 2, [9, 11], [[9, 10, 13], [10, 11, 39]]⟩,
  ⟨[(2, 7), (5, 8)], 2, [31, 34], [[34, 36, 38], [31, 33, 38]]⟩,
  ⟨[(3, 7), (5, 8)], 2, [3, 7], [[7, 8, 11], [3, 4, 8]]⟩,
  ⟨[(5, 8)], 1, [25, 26], [[25, 26, 34]]⟩,
  ⟨[(1, 9)], 2, [24, 27], [[27, 28, 29], [24, 25, 28]]⟩,
  ⟨[(3, 9)], 1, [20, 21], [[20, 21, 31]]⟩,
  ⟨[(6, 10)], 2, [14, 17], [[17, 18, 20], [14, 15, 18]]⟩,
  ⟨[(1, 9), (6, 10)], 2, [19, 22], [[22, 23, 26], [19, 21, 23]]⟩,
  ⟨[(1, 7), (2, 5), (3, 5), (5, 7), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37513, 38425225, 2249353, 1161, 17, 33, 8589972105, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [], [18], [], [9], [], [], [8, 9], [], [12], [], [], [12, 14], [], [3], [], [2, 3], [], [], [1], [], [], [0, 1], [], [6], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25], [2, 3, 4], [12, 14, 15], [], [0, 1, 7], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 23, 24], [0, 1, 2, 3, 4, 7, 10, 11], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25], [2, 3, 4, 11], [8, 9, 13], [12, 14, 15, 16], [21], [8, 9, 12, 13, 14, 15, 16, 17], [8, 9, 12, 13, 14, 15, 16, 17, 21, 23], [18, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0201


open D0201
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0201
namespace Bench.D0203
namespace D0203
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 17), (3, 4), (3, 16), (3, 17), (4, 5), (4, 16), (5, 6), (5, 12), (5, 16), (6, 7), (6, 12), (6, 18), (7, 8), (7, 18), (8, 9), (8, 15), (8, 18), (9, 10), (9, 15), (10, 11), (10, 14), (10, 15), (11, 14), (11, 19), (12, 13), (12, 16), (12, 18), (13, 14), (13, 16), (13, 17), (13, 18), (13, 19), (14, 15), (14, 18), (14, 19), (15, 18), (16, 17), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 37, 40], [[34, 37, 40]]⟩,
  ⟨[(1, 2)], 1, [31, 33], [[31, 33, 37]]⟩,
  ⟨[(2, 3)], 1, [32, 35], [[31, 32, 35]]⟩,
  ⟨[], 1, [36, 43], [[35, 36, 43]]⟩,
  ⟨[(0, 5)], 2, [41, 44], [[34, 38, 41], [36, 38, 44]]⟩,
  ⟨[(4, 5)], 1, [29, 30], [[29, 30, 41]]⟩,
  ⟨[], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(4, 5)], 2, [0, 4], [[4, 5, 44], [0, 2, 5]]⟩,
  ⟨[(0, 6)], 1, [9, 10], [[9, 10, 43]]⟩,
  ⟨[(6, 7)], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(3, 7)], 2, [11, 14], [[14, 15, 32], [11, 12, 15]]⟩,
  ⟨[(0, 7), (6, 8)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(2, 7), (6, 8)], 2, [13, 18], [[17, 18, 33], [13, 14, 17]]⟩,
  ⟨[(4, 8)], 1, [26, 27], [[26, 27, 29]]⟩,
  ⟨[(1, 8)], 2, [28, 42], [[27, 28, 39], [39, 40, 42]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 42]]⟩,
  ⟨[(4, 9)], 2, [16, 19], [[19, 20, 23], [16, 18, 20]]⟩,
  ⟨[(4, 9), (8, 10)], 2, [21, 24], [[21, 22, 25], [24, 25, 28]]⟩,
  ⟨[(0, 5), (1, 2), (2, 6), (4, 5), (5, 7), (6, 7), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 2147502409, 153692489, 4794697, 585, 17, 272713, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [17], [], [10], [], [], [10, 11], [], [14], [], [], [13, 14], [], [9], [], [], [3], [], [], [2, 3], [], [0], [], [], [0, 1], [7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25], [], [12, 13, 14], [8, 9], [0, 1, 2, 3, 4, 5, 6, 8, 9, 24, 25], [12, 13, 14, 23], [10, 11, 12, 13, 14, 15, 22, 23], [8, 9, 24], [10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23], [0, 1, 5], [0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25], [2, 3, 4], [10, 11, 15], [16, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0203


open D0203
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0203
namespace Bench.D0204
namespace D0204
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 15), (2, 17), (3, 4), (3, 15), (3, 16), (4, 5), (4, 16), (5, 6), (5, 13), (5, 16), (6, 7), (6, 13), (7, 8), (7, 13), (7, 14), (8, 9), (8, 14), (9, 10), (9, 14), (9, 18), (10, 11), (10, 18), (11, 18), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (13, 16), (14, 18), (15, 16), (15, 17), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [7, 8, 42], [[7, 8, 42]]⟩,
  ⟨[(1, 2)], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[], 1, [5, 43], [[4, 5, 43]]⟩,
  ⟨[(1, 3)], 2, [33, 37], [[33, 35, 42], [35, 37, 43]]⟩,
  ⟨[(3, 4)], 1, [34, 41], [[33, 34, 41]]⟩,
  ⟨[(0, 4)], 2, [6, 11], [[10, 11, 41], [6, 7, 10]]⟩,
  ⟨[(1, 5)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [30], [[1, 2, 30]]⟩,
  ⟨[(3, 5)], 2, [29, 36], [[29, 30, 44], [36, 37, 44]]⟩,
  ⟨[], 1, [32, 40], [[32, 36, 40]]⟩,
  ⟨[(0, 7)], 2, [38, 39], [[31, 32, 38], [31, 34, 39]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 39]]⟩,
  ⟨[(1, 7)], 2, [9, 12], [[9, 11, 13], [12, 13, 16]]⟩,
  ⟨[(5, 8)], 1, [27, 28], [[27, 28, 29]]⟩,
  ⟨[(0, 8)], 2, [24, 25], [[24, 26, 28], [25, 26, 40]]⟩,
  ⟨[(6, 9)], 1, [20, 21], [[20, 21, 38]]⟩,
  ⟨[(1, 10)], 2, [14, 17], [[14, 15, 18], [17, 18, 20]]⟩,
  ⟨[(1, 9), (6, 10)], 2, [19, 22], [[19, 21, 23], [22, 23, 25]]⟩,
  ⟨[(0, 3), (1, 2), (2, 4), (3, 7), (4, 5), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2147521097, 37449, 2249289, 137, 2121, 17, 71979593, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [17], [], [], [24], [], [19], [], [], [8], [], [], [8, 9], [], [2], [], [2, 3], [], [], [0], [], [0, 1], [], [], [5], [5, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [2, 3, 4, 11], [8, 9, 10, 12, 18, 19, 20], [8, 9, 10, 12], [8, 9, 10, 12, 18, 19, 20, 21, 24, 25], [0, 1, 2, 3, 4, 6, 11, 13], [8, 9, 10, 12, 17, 18, 19, 20, 21, 22, 23, 24, 25], [2, 3, 4], [8, 9, 10], [0, 1, 6], [18, 19], [24, 25], [17, 23], [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0204


open D0204
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0204
namespace Bench.D0205
namespace D0205
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 13), (1, 19), (2, 3), (2, 13), (3, 4), (3, 13), (3, 14), (4, 5), (4, 14), (4, 16), (5, 6), (5, 16), (6, 7), (6, 15), (6, 16), (7, 8), (7, 15), (8, 9), (8, 15), (8, 18), (9, 10), (9, 17), (9, 18), (10, 11), (10, 17), (11, 17), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (13, 19), (14, 16), (15, 16), (15, 18), (17, 18), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 30], [[1, 2, 30]]⟩,
  ⟨[], 1, [29, 44], [[29, 30, 44]]⟩,
  ⟨[], 1, [35, 37], [[35, 37, 44]]⟩,
  ⟨[], 1, [31, 39], [[31, 37, 39]]⟩,
  ⟨[(0, 3)], 2, [0, 4], [[0, 2, 5], [4, 5, 39]]⟩,
  ⟨[(1, 4)], 1, [27, 28], [[27, 28, 29]]⟩,
  ⟨[(2, 5)], 1, [36, 43], [[35, 36, 43]]⟩,
  ⟨[(2, 5)], 2, [24, 26], [[24, 25, 28], [25, 26, 43]]⟩,
  ⟨[(0, 6)], 1, [32, 38], [[31, 32, 38]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 38]]⟩,
  ⟨[(1, 8)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(2, 8)], 1, [33, 42], [[33, 36, 42]]⟩,
  ⟨[(6, 9)], 2, [40, 41], [[32, 34, 40], [33, 34, 41]]⟩,
  ⟨[(0, 8), (6, 9)], 2, [21, 22], [[21, 23, 26], [22, 23, 42]]⟩,
  ⟨[(0, 8), (1, 9)], 2, [8, 13], [[8, 10, 12], [12, 13, 40]]⟩,
  ⟨[], 1, [11, 15], [[11, 13, 15]]⟩,
  ⟨[(6, 9)], 2, [14, 17], [[14, 15, 18], [17, 18, 41]]⟩,
  ⟨[(1, 9)], 2, [16, 19], [[16, 17, 20], [19, 20, 22]]⟩,
  ⟨[(0, 3), (1, 7), (3, 8), (4, 6), (5, 7), (6, 9), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2147483665, 17, 1097, 149833, 8521, 36260169, 8997193, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [20], [], [13], [], [12, 13], [], [], [5], [], [], [4], [], [], [2, 4], [], [0], [], [0, 1], [], [], [], [7], [], [16], [16, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [12, 13, 14, 15], [2, 3, 4, 5, 6, 9, 10, 12, 13, 14, 15], [5, 6, 9, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15], [20, 21, 22], [12, 13, 14], [20, 21], [5, 6], [2, 3, 4], [0, 1, 8], [7, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0205


open D0205
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0205
namespace Bench.D0306
namespace D0306
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 16), (1, 20), (2, 3), (2, 14), (2, 16), (2, 17), (3, 4), (3, 17), (4, 5), (4, 17), (4, 19), (5, 6), (5, 19), (6, 7), (6, 18), (6, 19), (7, 8), (7, 15), (7, 18), (8, 9), (8, 13), (8, 14), (8, 15), (9, 10), (9, 13), (10, 11), (10, 12), (10, 13), (11, 12), (11, 20), (12, 13), (12, 14), (12, 16), (12, 20), (13, 14), (14, 15), (14, 16), (14, 17), (15, 17), (15, 18), (16, 20), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 35, 38], [[34, 35, 38]]⟩,
  ⟨[(0, 2)], 1, [30, 31], [[30, 31, 34]]⟩,
  ⟨[(2, 3)], 1, [29, 32], [[29, 30, 32]]⟩,
  ⟨[(1, 4)], 1, [36, 40], [[35, 36, 40]]⟩,
  ⟨[(1, 5)], 2, [33, 44], [[32, 33, 37], [36, 37, 44]]⟩,
  ⟨[(4, 5)], 1, [2], [[1, 2, 33]]⟩,
  ⟨[], 2, [0, 4], [[4, 5, 44], [0, 2, 5]]⟩,
  ⟨[(0, 5)], 1, [24, 25], [[24, 25, 38]]⟩,
  ⟨[(1, 6)], 1, [7, 8], [[7, 8, 40]]⟩,
  ⟨[(6, 7)], 1, [9, 41], [[7, 9, 41]]⟩,
  ⟨[(1, 7)], 2, [26, 42], [[39, 41, 42], [25, 26, 39]]⟩,
  ⟨[], 1, [43, 45], [[42, 43, 45]]⟩,
  ⟨[(7, 9)], 2, [20, 22], [[21, 22, 43], [20, 21, 26]]⟩,
  ⟨[(0, 8), (6, 9)], 2, [3], [[3, 4, 8]]⟩,
  ⟨[(2, 7), (5, 8)], 2, [23, 27], [[27, 28, 31], [23, 24, 28]]⟩,
  ⟨[(2, 8)], 1, [46, 47], [[45, 46, 47]]⟩,
  ⟨[(6, 8)], 2, [17, 19], [[18, 19, 47], [17, 18, 22]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 19]]⟩,
  ⟨[(6, 9)], 2, [12, 13], [[13, 14, 46], [12, 14, 16]]⟩,
  ⟨[(1, 9)], 2, [6, 10], [[6, 9, 11], [10, 11, 13]]⟩,
  ⟨[(0, 4), (1, 5), (2, 9), (3, 10), (4, 5), (5, 6), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1217565769, 17994825, 137, 2266185, 17, 521, 300105, 17481, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [20], [], [], [10], [], [], [0], [], [0, 1], [], [], [3], [], [], [3, 4], [], [], [6], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16], [12], [], [9], [], [], [8, 9], [25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27], [8, 9, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 24, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 18], [0, 1, 2, 3, 4, 5, 6, 7, 11, 13, 14, 16], [10, 17], [16], [0, 1, 2, 3, 4, 5, 6, 7, 11, 13], [6, 11], [19, 20], [0, 1, 2, 3, 4, 5, 7], [0, 1, 2], [3, 4, 5]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0306


open D0306
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0306
namespace Bench.D0353
namespace D0353
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 14), (1, 15), (1, 18), (1, 20), (2, 3), (2, 14), (3, 4), (3, 14), (3, 16), (4, 5), (4, 16), (5, 6), (5, 12), (5, 16), (6, 7), (6, 12), (6, 13), (7, 8), (7, 13), (8, 9), (8, 13), (8, 19), (9, 10), (9, 17), (9, 19), (10, 11), (10, 17), (11, 17), (11, 20), (12, 13), (12, 14), (12, 16), (12, 18), (12, 19), (13, 19), (14, 16), (14, 18), (15, 17), (15, 18), (15, 19), (15, 20), (17, 19), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [41, 44, 46], [[41, 44, 46]]⟩,
  ⟨[(0, 2)], 1, [43, 45], [[41, 43, 45]]⟩,
  ⟨[(0, 3)], 1, [31, 32], [[31, 32, 46]]⟩,
  ⟨[(0, 4)], 1, [27, 28], [[27, 28, 45]]⟩,
  ⟨[(3, 5)], 2, [26, 29], [[26, 27, 30], [29, 30, 31]]⟩,
  ⟨[(0, 5)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(1, 4)], 2, [0, 5], [[5, 7, 44], [0, 2, 7]]⟩,
  ⟨[(2, 5)], 1, [42, 47], [[42, 43, 47]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 47]]⟩,
  ⟨[(3, 7)], 1, [23, 25], [[23, 25, 28]]⟩,
  ⟨[(3, 7)], 2, [24, 33], [[33, 37, 38], [24, 25, 38]]⟩,
  ⟨[(2, 7), (5, 8)], 2, [6], [[5, 6, 42]]⟩,
  ⟨[], 2, [4, 34], [[4, 6, 40], [34, 36, 40]]⟩,
  ⟨[(5, 7)], 1, [19, 20], [[19, 20, 33]]⟩,
  ⟨[(7, 8)], 1, [15, 16], [[15, 16, 19]]⟩,
  ⟨[(5, 8)], 2, [17, 39], [[16, 17, 35], [34, 35, 39]]⟩,
  ⟨[(2, 8), (7, 9)], 2, [18, 21], [[21, 22, 24], [18, 20, 22]]⟩,
  ⟨[(2, 9)], 1, [13, 14], [[13, 14, 17]]⟩,
  ⟨[(7, 9)], 2, [10, 11], [[10, 12, 14], [11, 12, 39]]⟩,
  ⟨[(6, 9)], 2, [3, 8], [[3, 4, 9], [8, 9, 11]]⟩,
  ⟨[(0, 4), (1, 9), (2, 10), (3, 6), (4, 7), (6, 8), (7, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[75017, 1090825, 17, 33, 4361, 145007881, 65, 35955977, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [], [20], [], [0], [], [0, 1], [], [], [2], [], [], [2, 4], [], [9], [], [], [6], [], [5, 6], [], [], [], [16], [], [22], [22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27], [9, 10], [0, 1, 2, 3, 4, 7, 8], [2, 4, 7], [0, 1, 2, 3, 4, 7, 8, 11, 12], [5, 6, 9, 10, 14, 15], [5, 6, 15], [0, 1, 3], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 24, 26], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18], [19, 20], [16, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0353


open D0353
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0353
namespace Bench.D0356
namespace D0356
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 16), (1, 17), (2, 3), (2, 16), (3, 4), (3, 12), (3, 16), (4, 5), (4, 12), (4, 14), (4, 15), (5, 6), (5, 15), (6, 7), (6, 13), (6, 15), (7, 8), (7, 13), (8, 9), (8, 13), (8, 18), (9, 10), (9, 18), (9, 20), (10, 11), (10, 20), (11, 17), (11, 19), (11, 20), (12, 14), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (13, 15), (13, 18), (14, 15), (14, 18), (16, 17), (17, 19), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 30], [[1, 2, 30]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 43], [[4, 5, 43]]⟩,
  ⟨[(0, 3)], 1, [31, 44], [[30, 31, 44]]⟩,
  ⟨[(0, 3)], 2, [34, 37], [[35, 37, 44], [34, 35, 43]]⟩,
  ⟨[(0, 4)], 1, [32, 47], [[31, 32, 47]]⟩,
  ⟨[(0, 4)], 2, [36, 46], [[45, 46, 47], [36, 37, 45]]⟩,
  ⟨[(0, 5)], 1, [28, 29], [[28, 29, 32]]⟩,
  ⟨[(0, 5)], 2, [25, 26], [[25, 27, 29], [26, 27, 46]]⟩,
  ⟨[(2, 6)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(3, 6)], 2, [6, 9], [[9, 10, 34], [6, 7, 10]]⟩,
  ⟨[(2, 7)], 1, [22, 24], [[22, 24, 26]]⟩,
  ⟨[(4, 8)], 1, [33, 42], [[33, 36, 42]]⟩,
  ⟨[(4, 8)], 2, [23, 38], [[23, 24, 40], [38, 40, 42]]⟩,
  ⟨[(4, 9)], 1, [12, 13], [[12, 13, 33]]⟩,
  ⟨[(4, 9)], 2, [14, 39], [[13, 14, 41], [38, 39, 41]]⟩,
  ⟨[(2, 9), (4, 10)], 2, [8], [[8, 9, 12]]⟩,
  ⟨[(4, 9)], 1, [18, 19], [[18, 19, 39]]⟩,
  ⟨[(2, 9)], 2, [11, 15], [[11, 14, 16], [15, 16, 19]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [17, 20], [[17, 18, 21], [20, 21, 23]]⟩,
  ⟨[(0, 1), (1, 3), (2, 6), (3, 4), (4, 6), (5, 8), (6, 9), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 297289, 8521, 16713, 17, 4, 17992009, 2454882633, 139626825],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [26], [], [15], [], [], [14, 15], [], [5], [], [], [], [2], [], [], [2, 3], [], [0], [], [0, 1], [], [], [12], [], [], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [16, 18], [5, 8], [13, 14, 15], [13, 14, 15, 23, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21], [2, 3, 4, 6, 7], [2, 3, 4], [0, 1, 9], [6], [0, 1, 2, 3, 4, 6, 7, 9, 10], [25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26], [12, 16, 17, 18, 19, 21], [12, 17], [16, 18, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0356


open D0356
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0356
noncomputable def D0193seed1_0 := weave 18 Bench.D0193.init Bench.D0201.init
noncomputable def D0193seed1_1 := weave 18 Bench.D0203.init Bench.D0204.init
noncomputable def D0193seed1_2 := weave 18 Bench.D0205.init Bench.D0306.init
noncomputable def D0193seed1_3 := weave 18 Bench.D0353.init Bench.D0356.init
noncomputable def D0193seed2_0 := weave 19 D0193seed1_0 D0193seed1_1
noncomputable def D0193seed2_1 := weave 19 D0193seed1_2 D0193seed1_3
noncomputable def D0193seed3_0 := weave 20 D0193seed2_0 D0193seed2_1
theorem D0193v0 : Verified Wide12x3.dims Wide12x3.wires D0193seed3_0 0 D0193seed3_0 := start _ _ _
theorem D0193ck8 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 8 D0193seed3_0 = true := by decide +kernel
theorem D0193v8 : Verified Wide12x3.dims Wide12x3.wires D0193seed3_0 8 (validMask Wide12x3.dims) := chunk_verified (n:=8) Wide12x3.good Wide12x3.perm D0193v0 D0193ck8
theorem D0193split3_0 : Full Wide12x2.dims Wide12x2.wires D0193seed2_0 8 ∧ Full Wide12x2.dims Wide12x2.wires D0193seed2_1 8 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0193v8
theorem D0193split2_0 : Full Wide12x1.dims Wide12x1.wires D0193seed1_0 8 ∧ Full Wide12x1.dims Wide12x1.wires D0193seed1_1 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0193split3_0.1
theorem D0193split2_1 : Full Wide12x1.dims Wide12x1.wires D0193seed1_2 8 ∧ Full Wide12x1.dims Wide12x1.wires D0193seed1_3 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0193split3_0.2
theorem D0193split1_0 : Full gs net Bench.D0193.init 8 ∧ Full gs net Bench.D0201.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0193split2_0.1
theorem D0193split1_1 : Full gs net Bench.D0203.init 8 ∧ Full gs net Bench.D0204.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0193split2_0.2
theorem D0193split1_2 : Full gs net Bench.D0205.init 8 ∧ Full gs net Bench.D0306.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0193split2_1.1
theorem D0193split1_3 : Full gs net Bench.D0353.init 8 ∧ Full gs net Bench.D0356.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0193split2_1.2
theorem Bench.D0193.result : Certified Bench.D0193.D0193.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0193.program_ok routing D0193split1_0.1
#print axioms Bench.D0193.result
theorem Bench.D0201.result : Certified Bench.D0201.D0201.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0201.program_ok routing D0193split1_0.2
#print axioms Bench.D0201.result
theorem Bench.D0203.result : Certified Bench.D0203.D0203.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0203.program_ok routing D0193split1_1.1
#print axioms Bench.D0203.result
theorem Bench.D0204.result : Certified Bench.D0204.D0204.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0204.program_ok routing D0193split1_1.2
#print axioms Bench.D0204.result
theorem Bench.D0205.result : Certified Bench.D0205.D0205.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0205.program_ok routing D0193split1_2.1
#print axioms Bench.D0205.result
theorem Bench.D0306.result : Certified Bench.D0306.D0306.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0306.program_ok routing D0193split1_2.2
#print axioms Bench.D0306.result
theorem Bench.D0353.result : Certified Bench.D0353.D0353.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0353.program_ok routing D0193split1_3.1
#print axioms Bench.D0353.result
theorem Bench.D0356.result : Certified Bench.D0356.D0356.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0356.program_ok routing D0193split1_3.2
#print axioms Bench.D0356.result
