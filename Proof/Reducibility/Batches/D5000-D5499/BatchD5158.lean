import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D5158
namespace D5158
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 15), (1, 2), (1, 14), (1, 15), (2, 3), (2, 13), (2, 14), (3, 4), (3, 13), (4, 5), (4, 12), (4, 13), (5, 6), (5, 12), (5, 18), (6, 7), (6, 18), (7, 8), (7, 18), (7, 20), (8, 9), (8, 20), (9, 10), (9, 19), (9, 20), (10, 11), (10, 16), (10, 19), (11, 15), (11, 16), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (15, 16), (16, 17), (16, 19), (17, 18), (17, 19), (17, 20), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 39], [[33, 34, 39]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 39]]⟩,
  ⟨[(0, 3)], 1, [32, 38], [[32, 33, 38]]⟩,
  ⟨[(2, 3)], 2, [3, 7], [[7, 8, 38], [3, 4, 8]]⟩,
  ⟨[(0, 4)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [30], [[1, 2, 30]]⟩,
  ⟨[(1, 4)], 2, [31, 35], [[30, 31, 40], [34, 35, 40]]⟩,
  ⟨[], 1, [36, 41], [[35, 36, 41]]⟩,
  ⟨[], 1, [42, 44], [[41, 42, 44]]⟩,
  ⟨[(4, 7)], 2, [27, 29], [[28, 29, 42], [27, 28, 31]]⟩,
  ⟨[(4, 7)], 1, [45, 47], [[44, 45, 47]]⟩,
  ⟨[(4, 7)], 2, [24, 26], [[24, 25, 29], [25, 26, 47]]⟩,
  ⟨[(4, 7), (5, 8)], 2, [37, 46], [[43, 45, 46], [36, 37, 43]]⟩,
  ⟨[(2, 8)], 1, [12, 13], [[12, 13, 32]]⟩,
  ⟨[(7, 9)], 2, [11, 16], [[15, 16, 37], [11, 12, 15]]⟩,
  ⟨[(0, 8), (7, 9)], 2, [6, 9], [[9, 10, 13], [6, 7, 10]]⟩,
  ⟨[(7, 9)], 1, [14, 18], [[14, 16, 18]]⟩,
  ⟨[(2, 9)], 2, [17, 21], [[20, 21, 46], [17, 18, 20]]⟩,
  ⟨[(5, 9)], 2, [19, 22], [[22, 23, 26], [19, 21, 23]]⟩,
  ⟨[(0, 1), (1, 3), (2, 8), (3, 7), (4, 7), (5, 8), (6, 8), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 137, 17, 4, 290081353, 68719481417, 68169, 38423113, 2247241],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [22], [], [], [24], [], [6], [], [], [5, 6], [], [8], [], [], [4], [], [3, 4], [], [], [1], [], [], [0, 1], [], [], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27], [16], [5, 6, 9], [5, 6, 9, 23, 24, 25], [5, 6, 9, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18], [], [7, 8], [23, 24], [22, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 7, 8, 10, 11, 12, 13, 14, 15, 17], [12, 15], [7, 8, 11], [0, 1, 2, 3, 4, 7, 8, 10, 11, 13, 14], [2, 3, 4, 7, 8, 10, 11], [2, 3, 4], [0, 1, 13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5158


open D5158
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5158
namespace Bench.D5468
namespace D5468
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 14), (0, 19), (1, 2), (1, 19), (2, 3), (2, 12), (2, 19), (3, 4), (3, 12), (3, 18), (4, 5), (4, 18), (5, 6), (5, 13), (5, 16), (5, 18), (6, 7), (6, 16), (6, 17), (7, 8), (7, 17), (8, 9), (8, 17), (8, 21), (9, 10), (9, 13), (9, 20), (9, 21), (10, 11), (10, 15), (10, 20), (11, 14), (11, 15), (12, 13), (12, 14), (12, 15), (12, 18), (12, 19), (12, 20), (13, 16), (13, 18), (13, 20), (13, 21), (14, 15), (14, 19), (15, 20), (16, 17), (16, 21), (17, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [23, 25, 29], [[23, 25, 29]]⟩,
  ⟨[], 1, [27, 44], [[27, 29, 44]]⟩,
  ⟨[], 1, [41, 49], [[41, 44, 49]]⟩,
  ⟨[(1, 3)], 2, [24, 48], [[24, 25, 50], [48, 49, 50]]⟩,
  ⟨[(1, 4)], 1, [15, 16], [[15, 16, 41]]⟩,
  ⟨[(1, 4)], 2, [14, 20], [[19, 20, 48], [14, 16, 19]]⟩,
  ⟨[(2, 5)], 1, [28, 43], [[27, 28, 43]]⟩,
  ⟨[], 1, [35, 40], [[35, 40, 43]]⟩,
  ⟨[(1, 7)], 2, [17, 38], [[35, 38, 42], [15, 17, 42]]⟩,
  ⟨[(2, 6), (3, 7)], 2, [18, 21], [[18, 20, 22], [21, 22, 24]]⟩,
  ⟨[(1, 7)], 1, [37, 47], [[37, 40, 47]]⟩,
  ⟨[(7, 8)], 1, [36, 45], [[36, 37, 45]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 45]]⟩,
  ⟨[(9, 10)], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(8, 9)], 2, [3, 39], [[2, 3, 46], [36, 39, 46]]⟩,
  ⟨[(5, 9), (7, 10)], 2, [26, 31], [[31, 32, 47], [26, 28, 32]]⟩,
  ⟨[(8, 9)], 2, [30], [[30, 31, 34]]⟩,
  ⟨[(7, 9)], 1, [7, 8], [[7, 8, 39]]⟩,
  ⟨[(3, 10)], 2, [6, 11], [[10, 11, 38], [6, 7, 10]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [0, 4], [[0, 3, 5], [4, 5, 8]]⟩,
  ⟨[(2, 9), (5, 10)], 2, [9, 12], [[9, 11, 13], [12, 13, 17]]⟩,
  ⟨[(0, 2), (1, 5), (2, 3), (3, 9), (4, 10), (5, 10), (7, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 37457, 4, 2225361489, 70225, 1069649, 2129, 8, 279204433, 35934801],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [2], [], [], [2, 3], [], [5], [], [], [0], [], [], [], [0, 1], [], [23], [], [], [16], [], [16, 17], [], [], [16, 17, 22, 23, 24, 25, 26, 27, 28, 29], [], [29], [], [], [9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [7], [0, 1, 4, 5, 18, 19], [2, 3, 6, 10, 11], [0, 1, 4, 5, 8, 9, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [4, 5], [2, 3, 6], [0, 1, 4, 5, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [24], [0, 1, 19], [16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29], [16, 17, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [10], [8, 9], [22, 23], [16, 17, 22, 23, 25, 26], [16, 17, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5468


open D5468
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5468
namespace Bench.D5473
namespace D5473
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 14), (0, 15), (0, 16), (1, 2), (1, 16), (2, 3), (2, 13), (2, 16), (3, 4), (3, 13), (4, 5), (4, 13), (4, 18), (5, 6), (5, 17), (5, 18), (6, 7), (6, 17), (6, 19), (7, 8), (7, 19), (8, 9), (8, 19), (8, 20), (9, 10), (9, 20), (10, 11), (10, 12), (10, 15), (10, 20), (11, 15), (12, 13), (12, 14), (12, 15), (12, 17), (12, 18), (12, 19), (12, 20), (13, 14), (13, 16), (13, 18), (14, 15), (14, 16), (17, 18), (17, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [29, 30, 35], [[29, 30, 35]]⟩,
  ⟨[], 1, [34, 43], [[34, 35, 43]]⟩,
  ⟨[(0, 3)], 1, [31, 39], [[29, 31, 39]]⟩,
  ⟨[], 1, [38, 47], [[38, 39, 47]]⟩,
  ⟨[(2, 5)], 1, [33, 40], [[33, 34, 40]]⟩,
  ⟨[(5, 6)], 1, [37, 42], [[33, 37, 42]]⟩,
  ⟨[(4, 7)], 2, [45, 46], [[36, 37, 45], [36, 38, 46]]⟩,
  ⟨[(0, 7)], 1, [2, 3], [[2, 3, 43]]⟩,
  ⟨[(5, 8)], 2, [4, 41], [[2, 4, 44], [40, 41, 44]]⟩,
  ⟨[(5, 8)], 1, [32], [[1, 3, 32]]⟩,
  ⟨[(1, 7)], 2, [28], [[28, 30, 32]]⟩,
  ⟨[(6, 7)], 1, [16, 17], [[16, 17, 45]]⟩,
  ⟨[(0, 8)], 2, [15, 20], [[19, 20, 46], [15, 16, 19]]⟩,
  ⟨[(0, 7), (4, 8)], 2, [12, 13], [[12, 14, 17], [13, 14, 42]]⟩,
  ⟨[(2, 8)], 1, [24, 25], [[24, 25, 47]]⟩,
  ⟨[(3, 8)], 2, [23, 26], [[26, 27, 31], [23, 25, 27]]⟩,
  ⟨[(3, 8), (4, 9)], 2, [18, 21], [[18, 20, 22], [21, 22, 24]]⟩,
  ⟨[(2, 9)], 1, [10, 11], [[10, 11, 13]]⟩,
  ⟨[(5, 9)], 2, [7, 9], [[7, 8, 11], [8, 9, 41]]⟩,
  ⟨[(1, 9)], 2, [0, 5], [[0, 4, 6], [5, 6, 9]]⟩,
  ⟨[(0, 9), (1, 10), (2, 10), (3, 5), (4, 7), (5, 9), (6, 8), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[614765729, 289, 4, 8, 16, 70817, 17569, 1086625, 35951777],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [0], [], [], [0, 1], [], [2], [], [2, 4], [], [], [], [10], [], [13], [], [], [5], [], [5, 6], [], [], [8], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 21, 22, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [5, 6, 7, 8, 9, 12, 13, 21, 24, 25], [5, 6, 7, 8, 9, 10, 12, 13, 14, 20, 21, 24, 25], [5, 6, 7, 8, 9, 24, 25], [7, 8, 25], [0, 1, 3, 17, 18], [0, 1, 3], [2, 4, 11], [19], [17], [10, 14], [12, 13], [5, 6, 9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5473


open D5473
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5473
namespace Bench.D5474
namespace D5474
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 17), (3, 4), (3, 12), (3, 17), (4, 5), (4, 12), (4, 16), (5, 6), (5, 16), (6, 7), (6, 16), (6, 19), (7, 8), (7, 19), (8, 9), (8, 14), (8, 15), (8, 19), (9, 10), (9, 13), (9, 14), (9, 20), (10, 11), (10, 20), (11, 18), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 18), (13, 20), (14, 15), (15, 16), (15, 19), (16, 19), (17, 18), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 4, 7], [[3, 4, 7]]⟩,
  ⟨[(1, 2)], 1, [5, 46], [[4, 5, 46]]⟩,
  ⟨[(1, 3)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(1, 3)], 2, [9, 38], [[37, 38, 46], [9, 10, 37]]⟩,
  ⟨[], 1, [33, 40], [[33, 38, 40]]⟩,
  ⟨[], 1, [41, 47], [[40, 41, 47]]⟩,
  ⟨[(5, 6)], 1, [26, 28], [[26, 28, 41]]⟩,
  ⟨[(4, 7)], 2, [27, 34], [[26, 27, 39], [33, 34, 39]]⟩,
  ⟨[(2, 7)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(5, 7)], 2, [32], [[31, 32, 47]]⟩,
  ⟨[(6, 7)], 1, [21, 22], [[21, 22, 27]]⟩,
  ⟨[(2, 7)], 2, [23, 35], [[22, 23, 42], [34, 35, 42]]⟩,
  ⟨[(3, 8)], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(3, 8)], 2, [13, 43], [[12, 13, 36], [35, 36, 43]]⟩,
  ⟨[(7, 8)], 2, [24, 45], [[23, 24, 44], [43, 44, 45]]⟩,
  ⟨[(4, 8), (6, 9)], 2, [25, 29], [[25, 28, 30], [29, 30, 32]]⟩,
  ⟨[(4, 9)], 1, [19, 20], [[19, 20, 24]]⟩,
  ⟨[(6, 9)], 2, [16, 17], [[16, 18, 20], [17, 18, 45]]⟩,
  ⟨[(7, 9)], 2, [11, 14], [[11, 13, 15], [14, 15, 17]]⟩,
  ⟨[(0, 5), (1, 5), (2, 5), (4, 9), (5, 10), (6, 7), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 69814601, 4802889, 8997193, 8521, 17, 4, 280905, 271141193],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [17], [], [27], [], [], [25, 27], [], [11], [], [], [0], [], [0, 1], [], [], [2], [], [], [], [2, 4], [], [], [14], [], [], [5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11], [9, 11], [24, 25, 27], [17, 23, 24, 25, 26, 27], [14, 18], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 22, 23, 24, 25, 26, 27], [20], [12], [0, 1, 2, 3, 4, 7, 8], [2, 4, 7], [0, 1, 3], [17, 26], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5474


open D5474
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5474
namespace Bench.D5476
namespace D5476
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 16), (1, 2), (1, 12), (1, 20), (2, 3), (2, 20), (3, 4), (3, 19), (3, 20), (4, 5), (4, 19), (5, 6), (5, 15), (5, 19), (6, 7), (6, 13), (6, 15), (7, 8), (7, 13), (7, 18), (8, 9), (8, 18), (9, 10), (9, 17), (9, 18), (10, 11), (10, 14), (10, 16), (10, 17), (11, 16), (12, 13), (12, 14), (12, 15), (12, 16), (12, 19), (12, 20), (13, 14), (13, 15), (13, 17), (13, 18), (14, 16), (14, 17), (15, 19), (17, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [29, 30, 43], [[29, 30, 43]]⟩,
  ⟨[(0, 2)], 1, [31, 44], [[29, 31, 44]]⟩,
  ⟨[(0, 3)], 1, [34, 36], [[34, 36, 43]]⟩,
  ⟨[(0, 4)], 2, [33, 41], [[39, 41, 44], [33, 34, 39]]⟩,
  ⟨[], 1, [42, 46], [[41, 42, 46]]⟩,
  ⟨[(2, 4)], 2, [25, 27], [[26, 27, 46], [25, 26, 31]]⟩,
  ⟨[(0, 5)], 1, [2, 3], [[2, 3, 36]]⟩,
  ⟨[], 1, [32], [[1, 3, 32]]⟩,
  ⟨[(1, 5)], 2, [28], [[28, 30, 32]]⟩,
  ⟨[(3, 5)], 1, [35, 40], [[33, 35, 40]]⟩,
  ⟨[(5, 6)], 1, [37, 45], [[35, 37, 45]]⟩,
  ⟨[(6, 7)], 1, [38, 47], [[37, 38, 47]]⟩,
  ⟨[(1, 8)], 2, [0, 6], [[5, 6, 38], [0, 2, 5]]⟩,
  ⟨[(5, 8)], 1, [18, 19], [[18, 19, 40]]⟩,
  ⟨[(6, 8)], 2, [14, 16], [[14, 15, 19], [15, 16, 45]]⟩,
  ⟨[(2, 8), (6, 9)], 2, [17, 22], [[17, 18, 21], [21, 22, 42]]⟩,
  ⟨[(1, 9)], 1, [10, 11], [[10, 11, 47]]⟩,
  ⟨[(5, 9)], 2, [4, 7], [[7, 8, 11], [4, 6, 8]]⟩,
  ⟨[(5, 9), (6, 10)], 2, [9, 12], [[9, 10, 13], [12, 13, 16]]⟩,
  ⟨[(0, 9), (1, 10)], 2, [20, 23], [[20, 22, 24], [23, 24, 27]]⟩,
  ⟨[(0, 7), (1, 5), (2, 6), (3, 7), (4, 5), (5, 6), (6, 8), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 283281, 580014737, 37521, 8, 76698257, 4346513, 1169, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [13], [], [], [5], [], [], [4, 5], [], [2], [], [], [2, 3], [], [], [9], [], [7], [], [], [0], [], [], [0, 1], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 26], [2, 3, 4, 5, 6, 10, 12, 13, 14, 15], [19], [4, 5, 6, 12, 13, 14], [12, 13], [0, 1, 7, 8, 20, 21, 22, 23, 26], [9, 11], [0, 1, 7, 8, 20, 22], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26], [21, 26], [2, 3, 10], [0, 1, 20], [4, 5, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5476


open D5476
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5476
namespace Bench.D5477
namespace D5477
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 15), (1, 16), (1, 19), (2, 3), (2, 15), (3, 4), (3, 12), (3, 15), (4, 5), (4, 12), (5, 6), (5, 12), (5, 14), (6, 7), (6, 14), (7, 8), (7, 13), (7, 14), (8, 9), (8, 13), (8, 17), (9, 10), (9, 17), (9, 20), (10, 11), (10, 20), (11, 18), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 17), (15, 16), (16, 17), (16, 18), (16, 19), (17, 18), (17, 20), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 46], [[30, 31, 46]]⟩,
  ⟨[], 1, [42, 43], [[42, 43, 46]]⟩,
  ⟨[(0, 2)], 2, [0, 5], [[0, 2, 6], [5, 6, 43]]⟩,
  ⟨[(0, 3)], 1, [41, 44], [[41, 42, 44]]⟩,
  ⟨[(0, 4)], 1, [4, 40], [[4, 5, 40]]⟩,
  ⟨[(3, 4)], 2, [35, 37], [[35, 36, 40], [36, 37, 41]]⟩,
  ⟨[(0, 4), (1, 5)], 2, [32, 45], [[30, 32, 47], [44, 45, 47]]⟩,
  ⟨[(4, 5)], 1, [28, 29], [[28, 29, 32]]⟩,
  ⟨[(4, 5)], 2, [25, 26], [[25, 27, 29], [26, 27, 45]]⟩,
  ⟨[], 1, [22, 24], [[22, 24, 26]]⟩,
  ⟨[(1, 6)], 2, [23, 33], [[23, 24, 39], [33, 37, 39]]⟩,
  ⟨[], 1, [34, 38], [[33, 34, 38]]⟩,
  ⟨[(6, 7)], 2, [19, 21], [[20, 21, 38], [19, 20, 23]]⟩,
  ⟨[(3, 8)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(0, 8)], 2, [7, 10], [[10, 11, 35], [7, 8, 11]]⟩,
  ⟨[(6, 9)], 1, [15, 16], [[15, 16, 34]]⟩,
  ⟨[(6, 10)], 2, [9, 12], [[9, 10, 13], [12, 13, 15]]⟩,
  ⟨[(3, 9), (6, 10)], 2, [14, 17], [[14, 16, 18], [17, 18, 21]]⟩,
  ⟨[(0, 2), (1, 2), (2, 8), (4, 6), (5, 9), (6, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1161, 1200777, 70281, 17, 33, 17453705, 1380602505, 4, 139088521],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [23], [], [7], [], [], [6, 7], [], [2], [], [2, 3], [], [], [0], [], [], [0, 1], [], [9], [], [], [13], [], [], [14], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [14, 16], [0, 1, 2, 3, 4, 8, 10], [2, 3, 4], [5, 6, 7], [5, 6, 7, 19, 21], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12], [0, 1, 8], [9, 11], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [23, 24], [13, 14, 15, 16, 17, 18], [13, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [14, 16, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5477


open D5477
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5477
namespace Bench.D5478
namespace D5478
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 16), (0, 17), (0, 18), (0, 20), (1, 2), (1, 20), (2, 3), (2, 19), (2, 20), (3, 4), (3, 19), (4, 5), (4, 13), (4, 19), (5, 6), (5, 13), (5, 15), (6, 7), (6, 15), (7, 8), (7, 14), (7, 15), (8, 9), (8, 12), (8, 14), (9, 10), (9, 12), (10, 11), (10, 12), (10, 18), (11, 18), (12, 13), (12, 14), (12, 16), (12, 18), (13, 14), (13, 15), (13, 16), (13, 17), (13, 19), (14, 15), (16, 17), (16, 18), (17, 19), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 32], [[1, 4, 32]]⟩,
  ⟨[(0, 1)], 1, [2, 44], [[2, 4, 44]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 44]]⟩,
  ⟨[(0, 2)], 2, [29, 30], [[30, 31, 36], [29, 31, 32]]⟩,
  ⟨[(1, 3)], 1, [3, 43], [[2, 3, 43]]⟩,
  ⟨[(0, 3)], 2, [33, 40], [[33, 35, 39], [39, 40, 43]]⟩,
  ⟨[(3, 4)], 1, [34, 37], [[33, 34, 37]]⟩,
  ⟨[(4, 5)], 1, [25, 26], [[25, 26, 34]]⟩,
  ⟨[(4, 6)], 1, [38, 42], [[37, 38, 42]]⟩,
  ⟨[(4, 6)], 2, [21, 23], [[21, 22, 26], [22, 23, 42]]⟩,
  ⟨[(4, 7)], 1, [17, 18], [[17, 18, 38]]⟩,
  ⟨[(4, 7)], 2, [16, 19], [[19, 20, 23], [16, 18, 20]]⟩,
  ⟨[(3, 8)], 1, [41, 45], [[40, 41, 45]]⟩,
  ⟨[(4, 9)], 2, [13, 15], [[13, 14, 17], [14, 15, 41]]⟩,
  ⟨[(0, 8), (4, 9)], 2, [5, 47], [[45, 46, 47], [3, 5, 46]]⟩,
  ⟨[(1, 8), (5, 9)], 2, [24, 27], [[27, 28, 30], [24, 25, 28]]⟩,
  ⟨[(4, 9)], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(5, 9)], 2, [8, 10], [[8, 9, 12], [9, 10, 47]]⟩,
  ⟨[(1, 9)], 2, [0, 6], [[0, 5, 7], [6, 7, 10]]⟩,
  ⟨[(0, 9), (1, 10), (2, 10), (3, 5), (4, 9), (5, 7), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[36251969, 18753, 4794689, 272705, 4, 8, 16, 577, 32],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [], [0], [], [], [0, 1], [], [2], [], [], [2, 4], [], [9], [], [], [13], [], [], [12, 13], [], [], [15], [], [6], [], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [9, 12, 13, 14, 15, 16, 17, 18, 19], [15, 18], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26], [9, 12, 13, 14, 16, 17], [9, 14], [0, 1, 2, 3, 4, 7, 8, 10, 11, 21, 22], [0, 1, 2, 3, 4, 7, 8, 10, 11], [2, 4, 10], [12, 13, 16], [22], [26], [0, 1, 3, 7, 8], [8], [0, 1, 3]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5478


open D5478
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5478
namespace Bench.D5479
namespace D5479
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 14), (0, 20), (1, 2), (1, 20), (2, 3), (2, 19), (2, 20), (3, 4), (3, 18), (3, 19), (4, 5), (4, 18), (5, 6), (5, 17), (5, 18), (6, 7), (6, 16), (6, 17), (7, 8), (7, 13), (7, 16), (8, 9), (8, 13), (9, 10), (9, 13), (9, 15), (10, 11), (10, 15), (11, 14), (11, 15), (12, 13), (12, 14), (12, 16), (12, 17), (12, 18), (12, 19), (12, 20), (13, 14), (13, 15), (13, 16), (14, 15), (16, 17), (17, 18), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [0, 4, 6], [[0, 4, 6]]⟩,
  ⟨[(1, 2)], 1, [2, 39], [[2, 4, 39]]⟩,
  ⟨[], 1, [38, 47], [[38, 39, 47]]⟩,
  ⟨[(1, 3)], 2, [5, 8], [[8, 9, 47], [5, 6, 9]]⟩,
  ⟨[(1, 4)], 1, [37, 46], [[37, 38, 46]]⟩,
  ⟨[(1, 4)], 2, [7, 11], [[11, 12, 46], [7, 8, 12]]⟩,
  ⟨[(2, 5)], 1, [3, 34], [[2, 3, 34]]⟩,
  ⟨[(5, 6)], 1, [31], [[1, 3, 31]]⟩,
  ⟨[(5, 6)], 1, [33, 40], [[33, 34, 40]]⟩,
  ⟨[(5, 6)], 2, [32, 41], [[40, 41, 43], [31, 32, 43]]⟩,
  ⟨[(1, 7)], 1, [36, 45], [[36, 37, 45]]⟩,
  ⟨[(5, 8)], 2, [42, 44], [[33, 35, 42], [35, 36, 44]]⟩,
  ⟨[(5, 8)], 1, [16, 17], [[16, 17, 45]]⟩,
  ⟨[(5, 9)], 2, [15, 19], [[19, 20, 44], [15, 16, 20]]⟩,
  ⟨[(2, 8), (5, 9)], 2, [10, 13], [[13, 14, 17], [10, 11, 14]]⟩,
  ⟨[(5, 8), (7, 9)], 2, [18, 22], [[18, 19, 23], [22, 23, 42]]⟩,
  ⟨[], 1, [21, 25], [[21, 22, 25]]⟩,
  ⟨[(1, 9)], 2, [24, 28], [[24, 25, 27], [27, 28, 41]]⟩,
  ⟨[(6, 9)], 2, [26, 29], [[26, 28, 30], [29, 30, 32]]⟩,
  ⟨[(1, 3), (2, 4), (3, 5), (4, 7), (5, 7), (6, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 4498593, 8, 287614113, 566433, 74913, 2209, 289, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [27], [], [], [24, 27], [], [], [21], [], [8], [], [], [7, 8], [], [], [10], [], [], [5], [], [4], [], [2, 4], [], [], [0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 21, 22, 23, 24, 25, 26, 27], [19], [7, 8, 9, 10, 11, 13, 14, 20, 21, 22, 23, 24, 25, 26, 27], [7, 8, 11, 14, 20, 21, 22, 23, 24, 25, 26, 27], [20, 21, 22, 23, 24, 25, 26, 27], [23, 24, 25, 26, 27], [26], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4], [5, 6], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [9, 10], [7, 8, 11], [20, 21], [23, 24, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5479


open D5479
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5479
noncomputable def D5158seed1_0 := weave 18 Bench.D5158.init Bench.D5468.init
noncomputable def D5158seed1_1 := weave 18 Bench.D5473.init Bench.D5474.init
noncomputable def D5158seed1_2 := weave 18 Bench.D5476.init Bench.D5477.init
noncomputable def D5158seed1_3 := weave 18 Bench.D5478.init Bench.D5479.init
noncomputable def D5158seed2_0 := weave 19 D5158seed1_0 D5158seed1_1
noncomputable def D5158seed2_1 := weave 19 D5158seed1_2 D5158seed1_3
noncomputable def D5158seed3_0 := weave 20 D5158seed2_0 D5158seed2_1
theorem D5158v0 : Verified Wide12x3.dims Wide12x3.wires D5158seed3_0 0 D5158seed3_0 := start _ _ _
theorem D5158ck8 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 8 D5158seed3_0 = true := by decide +kernel
theorem D5158v8 : Verified Wide12x3.dims Wide12x3.wires D5158seed3_0 8 (validMask Wide12x3.dims) := chunk_verified (n:=8) Wide12x3.good Wide12x3.perm D5158v0 D5158ck8
theorem D5158split3_0 : Full Wide12x2.dims Wide12x2.wires D5158seed2_0 8 ∧ Full Wide12x2.dims Wide12x2.wires D5158seed2_1 8 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D5158v8
theorem D5158split2_0 : Full Wide12x1.dims Wide12x1.wires D5158seed1_0 8 ∧ Full Wide12x1.dims Wide12x1.wires D5158seed1_1 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D5158split3_0.1
theorem D5158split2_1 : Full Wide12x1.dims Wide12x1.wires D5158seed1_2 8 ∧ Full Wide12x1.dims Wide12x1.wires D5158seed1_3 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D5158split3_0.2
theorem D5158split1_0 : Full gs net Bench.D5158.init 8 ∧ Full gs net Bench.D5468.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5158split2_0.1
theorem D5158split1_1 : Full gs net Bench.D5473.init 8 ∧ Full gs net Bench.D5474.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5158split2_0.2
theorem D5158split1_2 : Full gs net Bench.D5476.init 8 ∧ Full gs net Bench.D5477.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5158split2_1.1
theorem D5158split1_3 : Full gs net Bench.D5478.init 8 ∧ Full gs net Bench.D5479.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5158split2_1.2
theorem Bench.D5158.result : Certified Bench.D5158.D5158.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5158.program_ok routing D5158split1_0.1
#print axioms Bench.D5158.result
theorem Bench.D5468.result : Certified Bench.D5468.D5468.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5468.program_ok routing D5158split1_0.2
#print axioms Bench.D5468.result
theorem Bench.D5473.result : Certified Bench.D5473.D5473.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5473.program_ok routing D5158split1_1.1
#print axioms Bench.D5473.result
theorem Bench.D5474.result : Certified Bench.D5474.D5474.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5474.program_ok routing D5158split1_1.2
#print axioms Bench.D5474.result
theorem Bench.D5476.result : Certified Bench.D5476.D5476.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5476.program_ok routing D5158split1_2.1
#print axioms Bench.D5476.result
theorem Bench.D5477.result : Certified Bench.D5477.D5477.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5477.program_ok routing D5158split1_2.2
#print axioms Bench.D5477.result
theorem Bench.D5478.result : Certified Bench.D5478.D5478.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5478.program_ok routing D5158split1_3.1
#print axioms Bench.D5478.result
theorem Bench.D5479.result : Certified Bench.D5479.D5479.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5479.program_ok routing D5158split1_3.2
#print axioms Bench.D5479.result
