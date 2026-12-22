import Wide12x2
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D5075
namespace D5075
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 14), (0, 17), (0, 19), (1, 2), (1, 17), (2, 3), (2, 15), (2, 17), (3, 4), (3, 15), (4, 5), (4, 12), (4, 15), (4, 18), (5, 6), (5, 18), (6, 7), (6, 13), (6, 16), (6, 18), (7, 8), (7, 16), (8, 9), (8, 16), (8, 20), (9, 10), (9, 20), (10, 11), (10, 12), (10, 14), (10, 20), (11, 14), (12, 13), (12, 14), (12, 15), (12, 18), (12, 19), (12, 20), (13, 16), (13, 18), (13, 20), (14, 19), (15, 17), (15, 19), (16, 20), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 37, 41], [[34, 37, 41]]⟩,
  ⟨[(0, 2)], 1, [39, 42], [[34, 39, 42]]⟩,
  ⟨[(0, 3)], 1, [19, 21], [[19, 21, 41]]⟩,
  ⟨[(0, 4)], 2, [20, 46], [[40, 42, 46], [19, 20, 40]]⟩,
  ⟨[(2, 4)], 1, [30, 32], [[30, 32, 39]]⟩,
  ⟨[(4, 5)], 1, [31, 35], [[30, 31, 35]]⟩,
  ⟨[(1, 6)], 1, [13, 15], [[13, 15, 37]]⟩,
  ⟨[(6, 7)], 1, [14, 36], [[13, 14, 36]]⟩,
  ⟨[(1, 7)], 2, [43, 45], [[36, 38, 45], [35, 38, 43]]⟩,
  ⟨[(5, 8)], 1, [29, 33], [[29, 31, 33]]⟩,
  ⟨[], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(7, 8)], 2, [4], [[2, 4, 43]]⟩,
  ⟨[(5, 7)], 2, [3, 44], [[3, 4, 47], [44, 45, 47]]⟩,
  ⟨[(2, 8)], 1, [25, 26], [[25, 26, 46]]⟩,
  ⟨[(4, 8)], 2, [24, 27], [[27, 28, 32], [24, 26, 28]]⟩,
  ⟨[(0, 8), (6, 9)], 2, [12, 16], [[12, 15, 17], [16, 17, 21]]⟩,
  ⟨[(3, 8), (4, 9)], 2, [18, 22], [[22, 23, 25], [18, 20, 23]]⟩,
  ⟨[(1, 9)], 1, [10, 11], [[10, 11, 14]]⟩,
  ⟨[(2, 9)], 2, [7, 9], [[7, 8, 11], [8, 9, 44]]⟩,
  ⟨[(7, 9)], 2, [0, 5], [[0, 3, 6], [5, 6, 9]]⟩,
  ⟨[(0, 9), (1, 10), (2, 7), (3, 7), (4, 7), (5, 7), (6, 8), (7, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9377, 595105, 4, 289, 1119393, 8, 33953, 16, 71636129],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [0], [], [], [0, 1], [], [2], [], [], [2, 4], [], [], [7], [], [], [], [7, 8], [], [6], [], [5, 6], [], [], [10], [], [5, 6, 7, 8, 9, 10, 11, 20, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [7, 8, 20, 25, 27], [0, 1, 2, 3, 4, 12, 13, 14, 17, 18, 19], [2, 4, 19], [20], [0, 1, 2, 3, 4, 12, 13, 17, 19], [5, 6, 7, 8, 11, 20, 23, 24, 25, 26, 27], [24], [7, 8, 25], [5, 6, 11, 23, 24], [14], [0, 1, 3], [0, 1, 3, 12, 13], [5, 6, 11], [12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5075


open D5075
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5075
namespace Bench.D5081
namespace D5081
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 14), (1, 15), (1, 19), (2, 3), (2, 15), (2, 20), (3, 4), (3, 20), (4, 5), (4, 16), (4, 20), (5, 6), (5, 16), (6, 7), (6, 12), (6, 16), (6, 17), (7, 8), (7, 17), (7, 21), (8, 9), (8, 21), (9, 10), (9, 18), (9, 21), (10, 11), (10, 12), (10, 13), (10, 18), (11, 13), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 19), (14, 15), (14, 19), (15, 16), (15, 20), (16, 20), (17, 18), (17, 21), (18, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 34], [[1, 2, 34]]⟩,
  ⟨[], 1, [33, 42], [[33, 34, 42]]⟩,
  ⟨[], 1, [41, 44], [[41, 42, 44]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[0, 2, 6], [4, 6, 44]]⟩,
  ⟨[(0, 3)], 1, [35, 36], [[35, 36, 41]]⟩,
  ⟨[(0, 3)], 2, [5, 37], [[36, 37, 43], [4, 5, 43]]⟩,
  ⟨[], 1, [38, 45], [[37, 38, 45]]⟩,
  ⟨[], 1, [46, 47], [[45, 46, 47]]⟩,
  ⟨[(3, 6)], 2, [3, 9], [[3, 5, 8], [8, 9, 46]]⟩,
  ⟨[(0, 5), (1, 6)], 2, [29, 30], [[29, 31, 33], [30, 31, 35]]⟩,
  ⟨[], 1, [32, 40], [[30, 32, 40]]⟩,
  ⟨[], 1, [39, 48], [[39, 40, 48]]⟩,
  ⟨[(4, 8)], 2, [19, 20], [[18, 20, 39], [18, 19, 38]]⟩,
  ⟨[(6, 8)], 1, [26, 27], [[26, 27, 32]]⟩,
  ⟨[(4, 8)], 2, [28, 49], [[27, 28, 50], [48, 49, 50]]⟩,
  ⟨[(6, 8)], 2, [17, 23], [[22, 23, 49], [17, 20, 22]]⟩,
  ⟨[(3, 9)], 1, [13, 14], [[13, 14, 47]]⟩,
  ⟨[(1, 9)], 2, [7, 10], [[7, 9, 11], [10, 11, 14]]⟩,
  ⟨[(3, 9), (6, 10)], 2, [21, 24], [[21, 23, 25], [24, 25, 28]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [12, 15], [[12, 13, 16], [15, 16, 19]]⟩,
  ⟨[(0, 2), (1, 2), (2, 3), (3, 6), (4, 9), (5, 10), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[300169, 2233635977, 17, 33, 9353, 1086601, 153261193, 4, 521, 8557705],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [25], [], [18], [], [], [4], [], [], [4, 5], [], [0], [], [], [0, 1], [], [], [8], [], [], [2], [], [], [2, 3], [], [2, 3, 7, 8, 9, 10, 11, 12, 14, 15], [], [11], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [2, 3, 7, 8, 9, 10, 11, 12, 14, 15, 17], [0, 1, 4, 5, 6, 13, 18, 19, 20, 21, 22, 23], [0, 1, 4, 5, 6, 13, 18, 19, 20, 21], [0, 1, 13], [12], [2, 3, 7, 8, 9, 10, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [23], [25, 26], [4, 5, 6, 18, 19, 20], [18, 19], [4, 5, 6], [2, 3, 7, 8, 9, 10], [7, 8], [2, 3, 9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5081


open D5081
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5081
namespace Bench.D5089
namespace D5089
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 16), (2, 17), (3, 4), (3, 16), (4, 5), (4, 15), (4, 16), (5, 6), (5, 15), (6, 7), (6, 14), (6, 15), (7, 8), (7, 13), (7, 14), (8, 9), (8, 13), (9, 10), (9, 12), (9, 13), (9, 19), (10, 11), (10, 19), (11, 18), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [17, 18, 40], [[17, 18, 40]]⟩,
  ⟨[(0, 2)], 1, [16, 21], [[16, 17, 21]]⟩,
  ⟨[(0, 3)], 1, [33, 34], [[33, 34, 40]]⟩,
  ⟨[(0, 4)], 2, [20, 32], [[32, 33, 39], [20, 21, 39]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 32]]⟩,
  ⟨[(4, 5)], 1, [27, 38], [[25, 27, 38]]⟩,
  ⟨[], 1, [37, 44], [[37, 38, 44]]⟩,
  ⟨[(6, 7)], 1, [36, 43], [[36, 37, 43]]⟩,
  ⟨[(0, 8)], 2, [41, 42], [[35, 36, 42], [34, 35, 41]]⟩,
  ⟨[(0, 8)], 1, [4, 5], [[4, 5, 43]]⟩,
  ⟨[(0, 9)], 2, [3, 7], [[3, 4, 8], [7, 8, 42]]⟩,
  ⟨[(3, 8), (4, 9)], 2, [19, 22], [[19, 20, 23], [22, 23, 26]]⟩,
  ⟨[(6, 9)], 1, [30, 31], [[30, 31, 44]]⟩,
  ⟨[(9, 10)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(0, 9)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(0, 8), (5, 9)], 2, [24, 28], [[24, 27, 29], [28, 29, 31]]⟩,
  ⟨[(4, 9)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(7, 9)], 2, [9, 12], [[12, 13, 41], [9, 10, 13]]⟩,
  ⟨[(1, 9)], 2, [11, 14], [[14, 15, 18], [11, 12, 15]]⟩,
  ⟨[(0, 5), (1, 3), (2, 7), (4, 9), (5, 10), (6, 7), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[38357577, 1133129, 150089, 4681, 137, 17, 4, 139020873],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [7], [], [], [12], [], [4], [], [], [3, 4], [], [1], [], [], [0, 1], [], [], [24], [], [10], [], [], [10, 11], [], [], [5], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [5, 6], [10, 11, 20], [10, 11, 20, 21, 22, 24], [0, 1, 10, 11, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 10, 11, 16, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 10, 11, 12, 13, 15, 16, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 7, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25], [19], [22, 24], [0, 1, 25], [2, 3, 4], [12, 13], [7, 14], [0, 1, 2, 3, 4, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5089


open D5089
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5089
namespace Bench.D5093
namespace D5093
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 15), (1, 2), (1, 14), (1, 15), (2, 3), (2, 13), (2, 14), (3, 4), (3, 13), (4, 5), (4, 12), (4, 13), (5, 6), (5, 12), (6, 7), (6, 12), (6, 17), (7, 8), (7, 17), (7, 19), (8, 9), (8, 19), (9, 10), (9, 18), (9, 19), (10, 11), (10, 16), (10, 18), (11, 15), (11, 16), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (14, 15), (15, 16), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [27, 28, 31], [[27, 28, 31]]⟩,
  ⟨[(1, 2)], 1, [29, 41], [[28, 29, 41]]⟩,
  ⟨[], 1, [40, 42], [[40, 41, 42]]⟩,
  ⟨[(1, 4)], 1, [30, 39], [[30, 31, 39]]⟩,
  ⟨[(3, 4)], 2, [34, 36], [[35, 36, 40], [34, 35, 39]]⟩,
  ⟨[(3, 5)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(4, 5)], 1, [33, 38], [[33, 34, 38]]⟩,
  ⟨[(4, 5)], 2, [0, 4], [[4, 5, 38], [0, 2, 5]]⟩,
  ⟨[], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(4, 6)], 2, [7, 32], [[32, 33, 37], [7, 8, 37]]⟩,
  ⟨[(2, 7)], 1, [24, 25], [[24, 25, 29]]⟩,
  ⟨[(1, 7)], 2, [26, 43], [[25, 26, 44], [42, 43, 44]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 43]]⟩,
  ⟨[(3, 9)], 2, [16, 17], [[16, 18, 20], [17, 18, 36]]⟩,
  ⟨[(3, 8), (7, 9)], 2, [19, 22], [[19, 21, 23], [22, 23, 26]]⟩,
  ⟨[(6, 9)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(2, 9)], 2, [9, 12], [[9, 10, 13], [12, 13, 32]]⟩,
  ⟨[(7, 9)], 2, [11, 14], [[14, 15, 17], [11, 12, 15]]⟩,
  ⟨[(0, 5), (1, 4), (3, 7), (4, 9), (5, 10), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 137, 17, 4, 290015817, 281161, 38357577, 2181705],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [17], [], [], [15], [], [4], [], [], [2, 4], [], [1], [], [0, 1], [], [], [7], [], [], [5], [], [], [5, 6], [], [], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25], [25], [2, 3, 4], [2, 3, 4, 13, 14, 15], [2, 3, 4, 13, 14, 15, 16, 17, 18], [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 20, 23, 24], [0, 1, 8], [14, 15], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24], [5, 6, 7, 9, 10, 11, 12, 23, 24], [12, 24], [5, 6, 7, 9, 10, 11], [7, 9], [5, 6, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5093


open D5093
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5093
noncomputable def D5075seed1_0 := weave 18 Bench.D5075.init Bench.D5081.init
noncomputable def D5075seed1_1 := weave 18 Bench.D5089.init Bench.D5093.init
noncomputable def D5075seed2_0 := weave 19 D5075seed1_0 D5075seed1_1
theorem D5075v0 : Verified Wide12x2.dims Wide12x2.wires D5075seed2_0 0 D5075seed2_0 := start _ _ _
theorem D5075ck11 : checkChunk Wide12x2.dims Wide12x2.wires (validMask Wide12x2.dims) 11 D5075seed2_0 = true := by decide +kernel
theorem D5075v11 : Verified Wide12x2.dims Wide12x2.wires D5075seed2_0 11 (validMask Wide12x2.dims) := chunk_verified (n:=11) Wide12x2.good Wide12x2.perm D5075v0 D5075ck11
theorem D5075split2_0 : Full Wide12x1.dims Wide12x1.wires D5075seed1_0 11 ∧ Full Wide12x1.dims Wide12x1.wires D5075seed1_1 11 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D5075v11
theorem D5075split1_0 : Full gs net Bench.D5075.init 11 ∧ Full gs net Bench.D5081.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5075split2_0.1
theorem D5075split1_1 : Full gs net Bench.D5089.init 11 ∧ Full gs net Bench.D5093.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5075split2_0.2
theorem Bench.D5075.result : Certified Bench.D5075.D5075.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5075.program_ok routing D5075split1_0.1
#print axioms Bench.D5075.result
theorem Bench.D5081.result : Certified Bench.D5081.D5081.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5081.program_ok routing D5075split1_0.2
#print axioms Bench.D5081.result
theorem Bench.D5089.result : Certified Bench.D5089.D5089.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5089.program_ok routing D5075split1_1.1
#print axioms Bench.D5089.result
theorem Bench.D5093.result : Certified Bench.D5093.D5093.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5093.program_ok routing D5075split1_1.2
#print axioms Bench.D5093.result
