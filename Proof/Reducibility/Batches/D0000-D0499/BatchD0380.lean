import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0380
namespace D0380
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 18), (1, 19), (2, 3), (2, 19), (3, 4), (3, 14), (3, 15), (3, 19), (4, 5), (4, 14), (5, 6), (5, 14), (5, 16), (6, 7), (6, 13), (6, 16), (7, 8), (7, 12), (7, 13), (8, 9), (8, 12), (8, 20), (9, 10), (9, 20), (10, 11), (10, 17), (10, 20), (11, 17), (11, 18), (12, 13), (12, 15), (12, 17), (12, 20), (13, 15), (13, 16), (14, 15), (14, 16), (15, 16), (15, 17), (15, 19), (17, 18), (17, 19), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[(0, 1)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[], 1, [5, 47], [[4, 5, 47]]⟩,
  ⟨[(0, 2)], 2, [31, 45], [[31, 32, 44], [44, 45, 47]]⟩,
  ⟨[(2, 3)], 1, [28, 29], [[28, 29, 31]]⟩,
  ⟨[], 1, [30, 46], [[29, 30, 46]]⟩,
  ⟨[(2, 5)], 1, [42, 43], [[42, 43, 45]]⟩,
  ⟨[(2, 6)], 2, [34, 36], [[34, 35, 42], [35, 36, 46]]⟩,
  ⟨[(5, 6)], 1, [33, 37], [[33, 34, 37]]⟩,
  ⟨[], 1, [38, 41], [[37, 38, 41]]⟩,
  ⟨[(6, 8)], 1, [21, 22], [[21, 22, 33]]⟩,
  ⟨[(7, 8)], 2, [17, 19], [[17, 18, 22], [18, 19, 38]]⟩,
  ⟨[(6, 9)], 1, [39, 40], [[39, 40, 41]]⟩,
  ⟨[(2, 10)], 2, [9, 11], [[9, 10, 39], [10, 11, 43]]⟩,
  ⟨[(0, 9)], 2, [3, 6], [[3, 5, 7], [6, 7, 11]]⟩,
  ⟨[(5, 9), (7, 10)], 2, [20, 25], [[24, 25, 36], [20, 21, 24]]⟩,
  ⟨[(2, 9), (6, 10)], 2, [14, 15], [[15, 16, 40], [14, 16, 19]]⟩,
  ⟨[(4, 9), (6, 10)], 2, [23, 26], [[26, 27, 30], [23, 25, 27]]⟩,
  ⟨[(0, 9), (6, 10)], 2, [8, 12], [[8, 9, 13], [12, 13, 15]]⟩,
  ⟨[(0, 1), (1, 5), (2, 7), (3, 9), (4, 10), (5, 10), (6, 8), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2249033, 282953, 585, 1097, 69961, 613568841, 4, 33, 34754889],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [26], [], [], [8], [], [], [], [8, 9], [], [0], [], [0, 1], [], [], [], [5], [], [], [13], [], [7], [], [], [3], [], [], [2, 3], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [13, 15], [0, 1, 4, 5, 10, 12, 13, 14, 15, 16, 17], [2, 3, 6, 7, 19, 21], [6, 7], [0, 1, 4, 5, 10, 12, 14, 16], [5, 14], [10], [0, 1, 4], [0, 1, 4, 10, 12], [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21], [8, 9, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [2, 3, 21], [25, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0380


open D0380
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0380
namespace Bench.D0381
namespace D0381
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 15), (1, 20), (2, 3), (2, 13), (2, 15), (3, 4), (3, 13), (3, 16), (4, 5), (4, 16), (5, 6), (5, 16), (5, 18), (6, 7), (6, 12), (6, 18), (7, 8), (7, 12), (7, 19), (8, 9), (8, 14), (8, 19), (9, 10), (9, 14), (9, 17), (10, 11), (10, 17), (11, 17), (11, 20), (12, 13), (12, 18), (12, 19), (13, 15), (13, 16), (13, 18), (13, 19), (14, 15), (14, 17), (14, 19), (15, 17), (15, 19), (15, 20), (16, 18), (17, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [40, 42, 44], [[40, 42, 44]]⟩,
  ⟨[(0, 2)], 1, [41, 43], [[40, 41, 43]]⟩,
  ⟨[(0, 3)], 1, [36, 39], [[36, 39, 44]]⟩,
  ⟨[(0, 4)], 1, [45, 47], [[43, 45, 47]]⟩,
  ⟨[(3, 5)], 1, [7, 8], [[7, 8, 36]]⟩,
  ⟨[(4, 5)], 2, [3, 5], [[4, 5, 45], [3, 4, 8]]⟩,
  ⟨[(1, 6)], 1, [24, 25], [[24, 25, 42]]⟩,
  ⟨[], 1, [20, 22], [[20, 22, 25]]⟩,
  ⟨[(0, 7)], 2, [21, 33], [[33, 35, 39], [21, 22, 35]]⟩,
  ⟨[(1, 8)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(3, 8)], 2, [31], [[31, 32, 47]]⟩,
  ⟨[(2, 7), (6, 8)], 2, [23, 28], [[23, 24, 27], [27, 28, 41]]⟩,
  ⟨[(2, 8)], 1, [17, 18], [[17, 18, 21]]⟩,
  ⟨[(1, 8)], 2, [19, 38], [[33, 34, 38], [18, 19, 34]]⟩,
  ⟨[(4, 9)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(4, 9)], 2, [11, 46], [[10, 11, 37], [37, 38, 46]]⟩,
  ⟨[(2, 9), (6, 10)], 2, [26, 29], [[29, 30, 31], [26, 28, 30]]⟩,
  ⟨[(2, 10)], 1, [9, 13], [[9, 11, 13]]⟩,
  ⟨[(6, 10)], 2, [12, 16], [[12, 13, 15], [15, 16, 46]]⟩,
  ⟨[(8, 10)], 2, [14], [[14, 16, 19]]⟩,
  ⟨[(0, 3), (1, 5), (2, 4), (3, 6), (4, 8), (5, 10), (6, 10), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[283209, 137, 17977929, 17, 2121, 278024777, 70217, 4346441, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [16], [], [], [22], [], [8], [], [], [3], [], [1, 3], [], [], [], [0], [], [11], [], [], [], [19], [], [12], [], [], [5], [4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 6, 7, 8, 9, 10], [0, 10], [11, 18], [22, 23], [6, 8], [1, 2, 3, 6, 7, 8], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 17, 18], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 17, 18, 19, 20, 22, 23, 25, 27], [12, 13], [19, 20], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 22, 23, 25, 26, 27], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 17, 18, 22, 23, 25], [16, 21], [1, 2, 3], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0381


open D0381
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0381
namespace Bench.D0382
namespace D0382
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 18), (3, 4), (3, 18), (3, 19), (4, 5), (4, 19), (5, 6), (5, 16), (5, 19), (6, 7), (6, 16), (7, 8), (7, 12), (7, 15), (7, 16), (8, 9), (8, 12), (9, 10), (9, 12), (9, 13), (10, 11), (10, 13), (10, 14), (11, 14), (11, 17), (11, 20), (12, 13), (12, 15), (13, 14), (13, 15), (14, 15), (14, 17), (15, 16), (15, 17), (15, 19), (16, 19), (17, 18), (17, 19), (17, 20), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 36, 37], [[35, 36, 37]]⟩,
  ⟨[(0, 2)], 1, [28, 29], [[28, 29, 35]]⟩,
  ⟨[(0, 3)], 1, [38, 40], [[37, 38, 40]]⟩,
  ⟨[(0, 4)], 2, [27, 31], [[30, 31, 38], [27, 29, 30]]⟩,
  ⟨[(2, 4)], 1, [24, 26], [[24, 26, 28]]⟩,
  ⟨[(1, 4)], 2, [25, 34], [[33, 34, 36], [25, 26, 33]]⟩,
  ⟨[(2, 5)], 1, [32, 45], [[31, 32, 45]]⟩,
  ⟨[], 1, [43, 47], [[43, 45, 47]]⟩,
  ⟨[(0, 7)], 2, [41, 46], [[40, 41, 44], [43, 44, 46]]⟩,
  ⟨[(5, 7)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(0, 6)], 2, [0, 4], [[0, 2, 5], [4, 5, 47]]⟩,
  ⟨[(2, 7)], 1, [19, 20], [[19, 20, 34]]⟩,
  ⟨[(0, 7)], 2, [21, 42], [[20, 21, 39], [39, 41, 42]]⟩,
  ⟨[(7, 8)], 1, [16, 17], [[16, 17, 21]]⟩,
  ⟨[(7, 8)], 2, [13, 15], [[13, 14, 17], [14, 15, 42]]⟩,
  ⟨[(0, 8), (4, 9)], 2, [18, 22], [[22, 23, 25], [18, 19, 23]]⟩,
  ⟨[(2, 9)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(5, 9)], 2, [6, 10], [[9, 10, 46], [6, 7, 9]]⟩,
  ⟨[(4, 9)], 2, [8, 11], [[8, 10, 12], [11, 12, 15]]⟩,
  ⟨[(0, 6), (1, 5), (2, 4), (3, 9), (4, 10), (5, 6), (6, 7), (7, 8), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[600393, 71641417, 558180681, 1124681, 18761, 2303011145, 17, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [13], [], [4], [], [3, 4], [], [], [0], [], [], [0, 1], [], [7], [], [], [], [7, 9], [], [6], [], [5, 6], [], [], [22], [], [24], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6, 21], [12], [22, 26], [5, 6, 12, 20, 21], [5, 6, 12, 20, 21, 22, 26, 27], [23, 24], [7, 9, 10], [5, 6, 12, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 7, 8, 9, 10, 11], [0, 1, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 16, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4], [13, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0382


open D0382
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0382
namespace Bench.D0383
namespace D0383
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 18), (1, 20), (2, 3), (2, 12), (2, 13), (2, 20), (3, 4), (3, 13), (4, 5), (4, 13), (4, 15), (5, 6), (5, 15), (5, 16), (6, 7), (6, 16), (6, 19), (7, 8), (7, 19), (8, 9), (8, 14), (8, 19), (9, 10), (9, 14), (9, 17), (10, 11), (10, 17), (11, 17), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 19), (12, 20), (13, 15), (14, 17), (14, 18), (14, 19), (14, 20), (15, 16), (16, 19), (17, 18), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [10, 11, 13], [[10, 11, 13]]⟩,
  ⟨[], 1, [14, 39], [[13, 14, 39]]⟩,
  ⟨[], 1, [33, 35], [[33, 35, 39]]⟩,
  ⟨[(1, 4)], 2, [6, 7], [[7, 8, 33], [6, 8, 11]]⟩,
  ⟨[(2, 4)], 1, [12, 16], [[12, 14, 16]]⟩,
  ⟨[(1, 4)], 2, [17, 36], [[35, 36, 44], [16, 17, 44]]⟩,
  ⟨[], 1, [37, 45], [[36, 37, 45]]⟩,
  ⟨[(4, 5)], 2, [15, 20], [[19, 20, 45], [15, 17, 19]]⟩,
  ⟨[(4, 6)], 1, [34, 42], [[34, 37, 42]]⟩,
  ⟨[(2, 7)], 2, [9, 43], [[7, 9, 38], [34, 38, 43]]⟩,
  ⟨[], 1, [41, 47], [[41, 43, 47]]⟩,
  ⟨[(6, 7)], 2, [3, 4], [[4, 5, 47], [3, 5, 9]]⟩,
  ⟨[(4, 8)], 1, [18, 22], [[18, 20, 22]]⟩,
  ⟨[(2, 8)], 2, [21, 24], [[24, 25, 42], [21, 22, 25]]⟩,
  ⟨[(4, 9)], 1, [0, 2], [[0, 2, 4]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(6, 9)], 2, [31, 40], [[31, 32, 46], [40, 41, 46]]⟩,
  ⟨[(4, 9)], 2, [23, 28], [[27, 28, 40], [23, 24, 27]]⟩,
  ⟨[(4, 9)], 2, [26, 29], [[29, 30, 31], [26, 28, 30]]⟩,
  ⟨[(0, 6), (1, 7), (2, 3), (3, 6), (4, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 265, 19174473, 17481, 136265, 279221321, 4, 1086537, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [7], [], [], [], [], [12], [], [24], [], [24, 27], [], [], [22], [], [], [18], [], [], [10], [], [], [9, 10], [], [3], [], [], [1], [0, 1], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [23], [8, 9, 10, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [23, 24, 25, 26, 27], [20, 21, 22, 23, 24, 25, 26, 27], [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [12, 14], [24, 26, 27], [2, 3], [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [8, 9, 10], [8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [21, 22], [17, 18], [2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [7, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0383


open D0383
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0383
namespace Bench.D0385
namespace D0385
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 18), (2, 19), (3, 4), (3, 14), (3, 18), (4, 5), (4, 14), (5, 6), (5, 14), (5, 15), (6, 7), (6, 15), (6, 16), (7, 8), (7, 16), (8, 9), (8, 12), (8, 16), (9, 10), (9, 12), (10, 11), (10, 12), (10, 13), (10, 17), (11, 17), (11, 20), (12, 13), (12, 15), (12, 16), (13, 14), (13, 15), (13, 17), (14, 15), (14, 17), (14, 18), (15, 16), (17, 18), (17, 19), (17, 20), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 1, [31, 45], [[31, 32, 45]]⟩,
  ⟨[(0, 2)], 2, [4, 44], [[44, 45, 47], [4, 5, 47]]⟩,
  ⟨[(0, 3)], 1, [27, 30], [[27, 30, 31]]⟩,
  ⟨[], 1, [29, 38], [[29, 30, 38]]⟩,
  ⟨[(4, 5)], 1, [28, 33], [[28, 29, 33]]⟩,
  ⟨[], 1, [34, 37], [[33, 34, 37]]⟩,
  ⟨[(4, 6)], 2, [39, 40], [[36, 37, 39], [36, 38, 40]]⟩,
  ⟨[(0, 6)], 2, [41, 46], [[43, 44, 46], [40, 41, 43]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 46]]⟩,
  ⟨[(6, 8)], 2, [6, 10], [[6, 7, 11], [10, 11, 41]]⟩,
  ⟨[(2, 7), (6, 8)], 2, [3], [[3, 4, 8]]⟩,
  ⟨[(0, 7)], 1, [15, 16], [[15, 16, 39]]⟩,
  ⟨[(6, 8)], 2, [9, 12], [[9, 10, 13], [12, 13, 15]]⟩,
  ⟨[(6, 8)], 1, [14, 18], [[14, 16, 18]]⟩,
  ⟨[(4, 8)], 2, [19, 35], [[18, 19, 42], [34, 35, 42]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 35]]⟩,
  ⟨[(5, 10)], 2, [22, 25], [[22, 23, 26], [25, 26, 28]]⟩,
  ⟨[(5, 9), (8, 10)], 2, [17, 20], [[20, 21, 24], [17, 19, 21]]⟩,
  ⟨[(0, 1), (3, 7), (4, 6), (5, 6), (6, 9), (7, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9589321, 575820361, 1097, 70217, 545353, 1112691273, 137, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [26], [], [], [11], [], [], [12], [], [8], [], [8, 9], [], [], [7], [], [], [1], [], [], [0, 1], [], [2], [], [2, 3], [], [], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [2, 3, 20], [0, 1, 4, 5, 6, 7], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 19, 20], [21], [8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21], [12, 13], [5, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26], [11, 14], [24, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0385


open D0385
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0385
namespace Bench.D0395
namespace D0395
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 18), (1, 20), (2, 3), (2, 17), (2, 19), (2, 20), (3, 4), (3, 17), (4, 5), (4, 16), (4, 17), (5, 6), (5, 16), (6, 7), (6, 13), (6, 16), (7, 8), (7, 12), (7, 13), (8, 9), (8, 12), (8, 15), (9, 10), (9, 14), (9, 15), (10, 11), (10, 14), (11, 14), (11, 18), (12, 13), (12, 15), (12, 19), (13, 16), (13, 19), (14, 15), (14, 18), (15, 18), (15, 19), (15, 20), (16, 17), (16, 19), (17, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [27, 28, 38], [[27, 28, 38]]⟩,
  ⟨[(0, 2)], 1, [26, 30], [[26, 27, 30]]⟩,
  ⟨[(0, 3)], 1, [39, 40], [[38, 39, 40]]⟩,
  ⟨[(0, 4)], 2, [29, 32], [[29, 30, 31], [31, 32, 39]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(0, 4)], 2, [5, 42], [[40, 42, 46], [4, 5, 46]]⟩,
  ⟨[(1, 5)], 1, [23, 25], [[23, 25, 28]]⟩,
  ⟨[], 1, [24, 34], [[24, 25, 34]]⟩,
  ⟨[(1, 6)], 2, [35, 47], [[41, 42, 47], [34, 35, 41]]⟩,
  ⟨[(4, 6)], 2, [3, 8], [[3, 5, 9], [8, 9, 47]]⟩,
  ⟨[(4, 7)], 1, [33, 37], [[33, 35, 37]]⟩,
  ⟨[(1, 8)], 2, [20, 22], [[21, 22, 33], [20, 21, 24]]⟩,
  ⟨[(1, 8)], 1, [36, 44], [[36, 37, 44]]⟩,
  ⟨[(4, 8)], 2, [7, 43], [[43, 44, 45], [7, 8, 45]]⟩,
  ⟨[(1, 8), (4, 9)], 2, [17, 19], [[17, 18, 22], [18, 19, 36]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 19]]⟩,
  ⟨[(4, 9)], 2, [12, 14], [[12, 13, 16], [13, 14, 43]]⟩,
  ⟨[(1, 9)], 2, [6, 10], [[10, 11, 14], [6, 7, 11]]⟩,
  ⟨[(1, 6), (2, 9), (3, 10), (4, 6), (5, 6), (6, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2266185, 300105, 143823945, 34772041, 9289, 137, 4, 265, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [21], [], [], [], [], [13], [], [1], [], [], [0, 1], [], [2], [], [], [2, 4], [], [], [5], [], [11], [], [], [], [18], [], [26], [23, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27], [5, 10], [11, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12], [2, 4, 6], [0, 1, 2, 3, 4, 6, 7, 8, 9], [18, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [0, 1, 3], [0, 1, 3, 7, 8], [8], [20, 21], [13, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0395


open D0395
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0395
namespace Bench.D0399
namespace D0399
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 20), (1, 21), (2, 3), (2, 20), (3, 4), (3, 12), (3, 17), (3, 20), (4, 5), (4, 17), (5, 6), (5, 14), (5, 17), (6, 7), (6, 14), (7, 8), (7, 13), (7, 14), (7, 15), (8, 9), (8, 13), (8, 18), (9, 10), (9, 18), (10, 11), (10, 12), (10, 18), (10, 19), (11, 19), (11, 21), (12, 16), (12, 17), (12, 18), (12, 19), (12, 20), (13, 15), (13, 16), (13, 18), (14, 15), (14, 17), (15, 16), (15, 17), (16, 17), (16, 18), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [39, 40, 44], [[39, 40, 44]]⟩,
  ⟨[(1, 2)], 1, [41, 47], [[40, 41, 47]]⟩,
  ⟨[(2, 3)], 1, [24, 25], [[24, 25, 41]]⟩,
  ⟨[(0, 4)], 2, [19, 22], [[20, 22, 39], [19, 20, 24]]⟩,
  ⟨[(1, 4)], 1, [45, 46], [[44, 45, 46]]⟩,
  ⟨[(2, 4)], 2, [35, 36], [[34, 36, 47], [34, 35, 46]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 36]]⟩,
  ⟨[(0, 5)], 2, [23, 26], [[26, 27, 30], [23, 25, 27]]⟩,
  ⟨[(1, 5), (2, 6)], 2, [21, 43], [[42, 43, 45], [21, 22, 42]]⟩,
  ⟨[(0, 6)], 1, [31, 37], [[29, 31, 37]]⟩,
  ⟨[(6, 7)], 1, [28, 32], [[28, 31, 32]]⟩,
  ⟨[(6, 8)], 1, [38, 48], [[37, 38, 48]]⟩,
  ⟨[(6, 8)], 2, [33, 50], [[32, 33, 49], [48, 49, 50]]⟩,
  ⟨[(4, 8), (6, 9)], 2, [10, 11], [[9, 10, 35], [9, 11, 38]]⟩,
  ⟨[(4, 9)], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(6, 8)], 2, [0, 4], [[0, 2, 5], [4, 5, 50]]⟩,
  ⟨[(4, 8)], 2, [3, 6], [[3, 4, 7], [6, 7, 11]]⟩,
  ⟨[(0, 9)], 1, [15, 16], [[15, 16, 43]]⟩,
  ⟨[(5, 10)], 2, [14, 17], [[14, 15, 18], [17, 18, 21]]⟩,
  ⟨[(5, 9), (6, 10)], 2, [8, 12], [[12, 13, 16], [8, 10, 13]]⟩,
  ⟨[(0, 4), (1, 8), (2, 4), (3, 9), (4, 10), (7, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 1200457, 37193, 4346185, 17179869769, 1097, 34230601, 2223657289, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [7], [], [5], [], [], [], [5, 6], [], [1], [], [], [0, 1], [], [2], [], [], [2, 3], [], [], [26], [], [], [20], [], [0, 1, 2, 3, 4, 10, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [19, 20], [], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [10], [0, 1, 2, 3, 4, 10, 17, 18, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 10, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [5, 6, 11], [25], [0, 1, 2, 3, 4, 10, 17, 18, 23, 24, 25, 29], [26, 27], [2, 3, 18], [0, 1, 4], [0, 1, 2, 3, 4, 10, 17, 18, 23, 24], [0, 1, 2, 3, 4, 17, 18], [10, 23], [0, 1, 2, 3, 4, 10, 17, 18, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 10, 11, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [7, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0399


open D0399
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0399
namespace Bench.D0401
namespace D0401
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 13), (1, 17), (2, 3), (2, 13), (3, 4), (3, 13), (3, 18), (4, 5), (4, 14), (4, 16), (4, 18), (5, 6), (5, 16), (5, 20), (6, 7), (6, 20), (6, 21), (7, 8), (7, 21), (8, 9), (8, 12), (8, 19), (8, 21), (9, 10), (9, 12), (10, 11), (10, 12), (10, 15), (11, 15), (11, 17), (12, 14), (12, 15), (12, 16), (12, 19), (13, 15), (13, 17), (13, 18), (14, 15), (14, 16), (14, 18), (15, 17), (15, 18), (16, 19), (16, 20), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [41, 43, 45], [[41, 43, 45]]⟩,
  ⟨[(1, 2)], 1, [12, 14], [[12, 14, 43]]⟩,
  ⟨[(1, 3)], 1, [38, 40], [[38, 40, 45]]⟩,
  ⟨[(1, 3)], 2, [8, 9], [[9, 10, 40], [8, 10, 14]]⟩,
  ⟨[(0, 4)], 1, [34, 35], [[34, 35, 41]]⟩,
  ⟨[(2, 5)], 2, [13, 36], [[34, 36, 42], [12, 13, 42]]⟩,
  ⟨[(4, 5)], 1, [11, 16], [[11, 13, 16]]⟩,
  ⟨[], 1, [17, 47], [[16, 17, 47]]⟩,
  ⟨[(4, 6)], 2, [37, 48], [[46, 47, 48], [36, 37, 46]]⟩,
  ⟨[(1, 7)], 1, [39, 44], [[38, 39, 44]]⟩,
  ⟨[(7, 8)], 1, [4, 5], [[4, 5, 39]]⟩,
  ⟨[(0, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 9)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [33], [[1, 2, 33]]⟩,
  ⟨[(7, 9)], 2, [32], [[32, 33, 44]]⟩,
  ⟨[(2, 8)], 2, [29, 30], [[29, 31, 32], [30, 31, 35]]⟩,
  ⟨[(6, 9)], 1, [24, 25], [[24, 25, 37]]⟩,
  ⟨[(6, 10)], 2, [23, 27], [[23, 24, 28], [27, 28, 30]]⟩,
  ⟨[(1, 9), (6, 10)], 2, [26, 50], [[25, 26, 49], [48, 49, 50]]⟩,
  ⟨[(4, 9)], 2, [15, 20], [[15, 17, 19], [19, 20, 50]]⟩,
  ⟨[(4, 9)], 2, [18, 21], [[18, 20, 22], [21, 22, 26]]⟩,
  ⟨[(0, 7), (1, 2), (2, 7), (4, 5), (6, 9), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[19171657, 17, 4425, 2292484425, 8521, 4, 1097, 35948873, 133449, 1083721],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [13], [], [14], [], [14, 15], [], [], [], [], [26], [], [21], [], [], [2], [], [], [0], [], [], [], [0, 1], [], [6], [], [6, 7], [], [9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 8, 18, 19, 20, 21, 22, 23], [6, 7, 10], [0, 1, 2, 3, 4, 5, 8, 18, 19, 20, 21], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [13, 16], [14, 15, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 18, 19, 20, 21, 22, 23, 24], [23], [26, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29], [0, 1, 2, 3, 4, 5, 18, 20, 21], [20, 21], [0, 1, 2, 3, 4, 5], [0, 1, 4], [2, 3]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0401


open D0401
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0401
noncomputable def D0380seed1_0 := weave 18 Bench.D0380.init Bench.D0381.init
noncomputable def D0380seed1_1 := weave 18 Bench.D0382.init Bench.D0383.init
noncomputable def D0380seed1_2 := weave 18 Bench.D0385.init Bench.D0395.init
noncomputable def D0380seed1_3 := weave 18 Bench.D0399.init Bench.D0401.init
noncomputable def D0380seed2_0 := weave 19 D0380seed1_0 D0380seed1_1
noncomputable def D0380seed2_1 := weave 19 D0380seed1_2 D0380seed1_3
noncomputable def D0380seed3_0 := weave 20 D0380seed2_0 D0380seed2_1
theorem D0380v0 : Verified Wide12x3.dims Wide12x3.wires D0380seed3_0 0 D0380seed3_0 := start _ _ _
theorem D0380ck7 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 7 D0380seed3_0 = true := by decide +kernel
theorem D0380v7 : Verified Wide12x3.dims Wide12x3.wires D0380seed3_0 7 (validMask Wide12x3.dims) := chunk_verified (n:=7) Wide12x3.good Wide12x3.perm D0380v0 D0380ck7
theorem D0380split3_0 : Full Wide12x2.dims Wide12x2.wires D0380seed2_0 7 ∧ Full Wide12x2.dims Wide12x2.wires D0380seed2_1 7 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0380v7
theorem D0380split2_0 : Full Wide12x1.dims Wide12x1.wires D0380seed1_0 7 ∧ Full Wide12x1.dims Wide12x1.wires D0380seed1_1 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0380split3_0.1
theorem D0380split2_1 : Full Wide12x1.dims Wide12x1.wires D0380seed1_2 7 ∧ Full Wide12x1.dims Wide12x1.wires D0380seed1_3 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0380split3_0.2
theorem D0380split1_0 : Full gs net Bench.D0380.init 7 ∧ Full gs net Bench.D0381.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0380split2_0.1
theorem D0380split1_1 : Full gs net Bench.D0382.init 7 ∧ Full gs net Bench.D0383.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0380split2_0.2
theorem D0380split1_2 : Full gs net Bench.D0385.init 7 ∧ Full gs net Bench.D0395.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0380split2_1.1
theorem D0380split1_3 : Full gs net Bench.D0399.init 7 ∧ Full gs net Bench.D0401.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0380split2_1.2
theorem Bench.D0380.result : Certified Bench.D0380.D0380.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0380.program_ok routing D0380split1_0.1
#print axioms Bench.D0380.result
theorem Bench.D0381.result : Certified Bench.D0381.D0381.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0381.program_ok routing D0380split1_0.2
#print axioms Bench.D0381.result
theorem Bench.D0382.result : Certified Bench.D0382.D0382.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0382.program_ok routing D0380split1_1.1
#print axioms Bench.D0382.result
theorem Bench.D0383.result : Certified Bench.D0383.D0383.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0383.program_ok routing D0380split1_1.2
#print axioms Bench.D0383.result
theorem Bench.D0385.result : Certified Bench.D0385.D0385.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0385.program_ok routing D0380split1_2.1
#print axioms Bench.D0385.result
theorem Bench.D0395.result : Certified Bench.D0395.D0395.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0395.program_ok routing D0380split1_2.2
#print axioms Bench.D0395.result
theorem Bench.D0399.result : Certified Bench.D0399.D0399.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0399.program_ok routing D0380split1_3.1
#print axioms Bench.D0399.result
theorem Bench.D0401.result : Certified Bench.D0401.D0401.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0401.program_ok routing D0380split1_3.2
#print axioms Bench.D0401.result
