import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D2674
namespace D2674
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 16), (2, 20), (3, 4), (3, 20), (4, 5), (4, 12), (4, 20), (5, 6), (5, 12), (6, 7), (6, 12), (6, 13), (7, 8), (7, 13), (8, 9), (8, 13), (8, 15), (9, 10), (9, 15), (9, 21), (10, 11), (10, 21), (11, 18), (11, 19), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 20), (13, 15), (14, 15), (14, 17), (14, 19), (14, 21), (15, 21), (16, 17), (16, 18), (16, 20), (17, 18), (17, 19), (18, 19), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [40, 41, 48], [[40, 41, 48]]⟩,
  ⟨[(1, 2)], 1, [42, 50], [[41, 42, 50]]⟩,
  ⟨[(2, 3)], 1, [39, 43], [[39, 42, 43]]⟩,
  ⟨[(0, 4)], 2, [34, 36], [[33, 36, 40], [33, 34, 39]]⟩,
  ⟨[(1, 4)], 1, [47, 49], [[47, 48, 49]]⟩,
  ⟨[(2, 4)], 2, [29, 31], [[29, 30, 49], [30, 31, 50]]⟩,
  ⟨[(4, 5)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(2, 5)], 2, [4, 44], [[4, 5, 45], [44, 45, 47]]⟩,
  ⟨[(4, 6)], 1, [27, 28], [[27, 28, 31]]⟩,
  ⟨[(0, 6)], 2, [24, 25], [[25, 26, 43], [24, 26, 28]]⟩,
  ⟨[(1, 6), (4, 7)], 2, [35], [[35, 36, 44]]⟩,
  ⟨[], 1, [37, 46], [[35, 37, 46]]⟩,
  ⟨[(5, 6)], 2, [3, 8], [[7, 8, 46], [3, 4, 7]]⟩,
  ⟨[], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[(5, 7)], 2, [9, 12], [[9, 10, 13], [12, 13, 37]]⟩,
  ⟨[(4, 8)], 1, [21, 23], [[21, 23, 25]]⟩,
  ⟨[(3, 8)], 2, [22, 32], [[32, 34, 38], [22, 23, 38]]⟩,
  ⟨[(8, 9)], 1, [19, 20], [[19, 20, 22]]⟩,
  ⟨[(8, 9)], 2, [16, 17], [[16, 18, 20], [17, 18, 32]]⟩,
  ⟨[(4, 9)], 2, [11, 14], [[14, 15, 17], [11, 12, 15]]⟩,
  ⟨[(0, 2), (1, 6), (2, 5), (3, 7), (4, 9), (5, 10), (6, 9), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 281161, 8589939273, 8997449, 17, 68719481417, 4, 1227442761, 265, 69814857],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [20], [], [12], [], [], [10], [], [], [8, 10], [], [1], [], [0, 1], [], [], [2], [], [2, 4], [], [], [7], [], [], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29], [], [16, 17], [0, 1, 3], [], [0, 1, 2, 3, 4, 5, 6], [8, 9, 10, 11, 12, 13], [], [8, 9, 10], [2, 4, 6], [0, 1, 2, 3, 4, 5, 6, 26], [25], [0, 1, 2, 3, 4, 5, 6, 7, 15, 16, 17, 23, 26, 27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 15, 26, 27], [7, 15], [8, 9, 10, 11, 12, 13, 14], [18, 20], [11, 12], [8, 9, 10, 11, 12, 13, 14, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 15, 16, 17, 23, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29], [16, 17, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2674


open D2674
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2674
namespace Bench.D2680
namespace D2680
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 22), (1, 2), (1, 19), (1, 22), (2, 3), (2, 19), (3, 4), (3, 13), (3, 19), (4, 5), (4, 13), (5, 6), (5, 12), (5, 13), (6, 7), (6, 12), (7, 8), (7, 12), (7, 18), (8, 9), (8, 18), (9, 10), (9, 18), (9, 21), (10, 11), (10, 14), (10, 17), (10, 20), (10, 21), (11, 20), (11, 22), (12, 13), (12, 15), (12, 18), (13, 14), (13, 15), (13, 16), (13, 17), (13, 19), (14, 15), (14, 17), (14, 21), (15, 18), (15, 21), (16, 17), (16, 19), (16, 20), (16, 22), (17, 20), (18, 21), (19, 22), (20, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 37, 41], [[36, 37, 41]]⟩,
  ⟨[(0, 2)], 1, [39, 42], [[36, 39, 42]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 42]]⟩,
  ⟨[(0, 4)], 2, [30, 45], [[27, 30, 43], [41, 43, 45]]⟩,
  ⟨[], 1, [44, 51], [[44, 45, 51]]⟩,
  ⟨[(1, 5)], 2, [33, 35], [[34, 35, 44], [33, 34, 37]]⟩,
  ⟨[(0, 5)], 1, [29, 50], [[28, 29, 50]]⟩,
  ⟨[], 1, [46, 48], [[46, 48, 50]]⟩,
  ⟨[], 1, [49, 53], [[48, 49, 53]]⟩,
  ⟨[(5, 7)], 2, [26, 32], [[31, 32, 53], [26, 29, 31]]⟩,
  ⟨[(1, 7), (3, 8)], 2, [23, 24], [[23, 25, 30], [24, 25, 51]]⟩,
  ⟨[(2, 7), (6, 8)], 2, [38], [[38, 39, 46]]⟩,
  ⟨[(5, 6)], 2, [40, 52], [[47, 49, 52], [38, 40, 47]]⟩,
  ⟨[(0, 7)], 1, [19, 20], [[19, 20, 35]]⟩,
  ⟨[(5, 7)], 2, [18, 21], [[18, 20, 22], [21, 22, 24]]⟩,
  ⟨[(3, 8)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(0, 7)], 2, [0, 4], [[0, 2, 5], [4, 5, 52]]⟩,
  ⟨[], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(6, 8)], 2, [6, 9], [[9, 10, 40], [6, 7, 10]]⟩,
  ⟨[(4, 9)], 1, [14, 15], [[14, 15, 33]]⟩,
  ⟨[(4, 9)], 2, [8, 11], [[11, 12, 15], [8, 9, 12]]⟩,
  ⟨[(4, 9), (5, 10)], 2, [13, 16], [[13, 14, 17], [16, 17, 19]]⟩,
  ⟨[(0, 7), (1, 6), (2, 8), (3, 4), (4, 5), (5, 9), (6, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 585, 145041737, 17179887945, 274877907529, 279259465, 1124681, 17, 547694921, 35989833, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [], [8], [], [7], [], [], [6, 7], [], [3], [], [], [2, 3], [], [0], [], [0, 1], [], [], [11], [], [11, 12], [], [], [], [], [], [17], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [2, 3, 4], [], [0, 1, 13], [0, 1, 2, 3, 4, 11, 12, 13, 17, 18, 24, 25, 26, 27, 28, 31], [2, 3, 4, 25], [], [0, 1, 2, 3, 4, 11, 12, 13, 17, 18, 24, 25, 26, 27, 28, 29, 30, 31], [5, 6, 7], [0, 1, 11, 12, 13, 17, 18, 24, 26, 27, 28], [29], [17, 27], [0, 1, 13, 24], [0, 1, 11, 12, 13, 18, 24, 26], [0, 1, 2, 3, 4, 11, 12, 13, 16, 17, 18, 24, 25, 26, 27, 28, 29, 30, 31], [5, 6, 7, 15], [0, 1, 2, 3, 4, 11, 12, 13, 16, 17, 18, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [5, 6, 7, 8, 9, 14, 15], [23], [11, 12, 18], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2680


open D2680
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2680
namespace Bench.D2712
namespace D2712
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 17), (1, 21), (2, 3), (2, 17), (3, 4), (3, 13), (3, 17), (4, 5), (4, 13), (5, 6), (5, 13), (5, 14), (6, 7), (6, 14), (7, 8), (7, 12), (7, 14), (8, 9), (8, 12), (8, 16), (9, 10), (9, 15), (9, 16), (9, 19), (10, 11), (10, 19), (10, 20), (11, 20), (11, 21), (12, 13), (12, 14), (12, 16), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (15, 16), (15, 18), (15, 19), (17, 18), (17, 20), (17, 21), (18, 19), (18, 20), (19, 20), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [24, 27, 29], [[24, 27, 29]]⟩,
  ⟨[(1, 2)], 1, [25, 43], [[25, 27, 43]]⟩,
  ⟨[(1, 3)], 1, [30, 49], [[29, 30, 49]]⟩,
  ⟨[(1, 3)], 2, [42, 48], [[42, 43, 47], [47, 48, 49]]⟩,
  ⟨[(3, 4)], 1, [37, 40], [[37, 40, 42]]⟩,
  ⟨[(3, 4)], 2, [39, 45], [[39, 40, 44], [44, 45, 48]]⟩,
  ⟨[], 1, [46, 50], [[45, 46, 50]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 50]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(5, 6)], 2, [0, 4], [[0, 2, 5], [4, 5, 46]]⟩,
  ⟨[(1, 6), (5, 7)], 2, [28], [[28, 30, 31]]⟩,
  ⟨[(2, 5), (3, 6)], 2, [26, 38], [[37, 38, 41], [25, 26, 41]]⟩,
  ⟨[], 1, [33, 35], [[33, 35, 38]]⟩,
  ⟨[(5, 6)], 2, [21, 22], [[22, 23, 35], [21, 23, 26]]⟩,
  ⟨[(5, 7)], 1, [34, 36], [[33, 34, 36]]⟩,
  ⟨[(5, 8)], 2, [18, 20], [[19, 20, 34], [18, 19, 22]]⟩,
  ⟨[(4, 8)], 1, [9, 10], [[9, 10, 39]]⟩,
  ⟨[(2, 8)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(4, 9)], 1, [16, 17], [[16, 17, 20]]⟩,
  ⟨[(5, 9)], 2, [13, 14], [[13, 15, 17], [14, 15, 36]]⟩,
  ⟨[(2, 9)], 2, [8, 11], [[8, 9, 12], [11, 12, 14]]⟩,
  ⟨[(0, 1), (1, 8), (2, 4), (3, 9), (4, 10), (5, 10), (6, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[600393, 585, 35145, 35989833, 8726857, 17, 1099511628361, 136653129, 1092954441, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [17], [], [6], [], [], [5, 6], [], [0], [], [0, 1], [], [], [2], [], [], [2, 4], [], [9], [], [], [], [12], [], [], [29], [], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 8, 10], [2, 4, 8], [9, 11], [0, 1, 3], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 8, 9, 10, 11, 13], [5, 6, 7], [], [12, 15], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 24], [28], [5, 6, 7, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22, 23, 24, 25, 26, 27, 28, 29], [17, 18], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 28], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29], [27, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2712


open D2712
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2712
namespace Bench.D2713
namespace D2713
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 14), (1, 2), (1, 14), (1, 16), (2, 3), (2, 16), (2, 17), (3, 4), (3, 17), (3, 18), (4, 5), (4, 18), (4, 21), (5, 6), (5, 20), (5, 21), (6, 7), (6, 12), (6, 20), (7, 8), (7, 12), (8, 9), (8, 12), (8, 15), (9, 10), (9, 15), (10, 11), (10, 13), (10, 15), (11, 13), (11, 14), (12, 13), (12, 15), (12, 19), (12, 20), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (13, 19), (14, 16), (16, 17), (17, 18), (18, 19), (18, 21), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [46, 47, 49], [[46, 47, 49]]⟩,
  ⟨[], 1, [48, 50], [[48, 49, 50]]⟩,
  ⟨[(1, 3)], 1, [13, 14], [[13, 14, 47]]⟩,
  ⟨[(1, 3)], 2, [12, 16], [[12, 14, 17], [16, 17, 50]]⟩,
  ⟨[(0, 4)], 1, [41, 42], [[41, 42, 46]]⟩,
  ⟨[(4, 5)], 1, [40, 45], [[40, 41, 45]]⟩,
  ⟨[(1, 5)], 2, [9, 10], [[10, 11, 45], [9, 11, 13]]⟩,
  ⟨[(1, 6)], 1, [39, 44], [[39, 40, 44]]⟩,
  ⟨[(1, 6)], 2, [6, 7], [[6, 8, 10], [7, 8, 44]]⟩,
  ⟨[(2, 6), (4, 7)], 2, [33, 36], [[33, 35, 42], [35, 36, 48]]⟩,
  ⟨[(6, 7)], 1, [34, 38], [[33, 34, 38]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 38]]⟩,
  ⟨[(8, 9)], 1, [28, 31], [[28, 29, 31]]⟩,
  ⟨[(1, 9)], 2, [32, 43], [[31, 32, 37], [37, 39, 43]]⟩,
  ⟨[(9, 10)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[], 2, [0, 5], [[0, 2, 4], [4, 5, 43]]⟩,
  ⟨[(4, 9)], 2, [3], [[3, 5, 7]]⟩,
  ⟨[(0, 8), (6, 9)], 2, [15, 19], [[19, 20, 36], [15, 16, 20]]⟩,
  ⟨[(7, 9)], 1, [24, 25], [[24, 25, 34]]⟩,
  ⟨[(0, 9)], 2, [23, 26], [[23, 25, 27], [26, 27, 30]]⟩,
  ⟨[(0, 9), (7, 10)], 2, [18, 21], [[18, 19, 22], [21, 22, 24]]⟩,
  ⟨[(0, 4), (1, 6), (3, 5), (4, 5), (5, 8), (6, 9), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[561737, 614765129, 4, 35951177, 33, 265, 2121, 34360300105, 70217, 16969],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [8], [], [], [7], [], [], [18], [], [], [22], [], [], [], [25], [], [], [6], [], [0], [], [0, 1], [], [], [2], [], [], [2, 3], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 14, 15], [0, 1, 4], [], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3, 14], [0, 1, 2, 3, 4, 5, 6, 7, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 14, 15, 16, 17, 22, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 14, 15, 16], [8, 9], [7, 19], [18, 21], [5, 6, 17, 22, 25, 26, 27, 28, 29], [22, 27], [5, 6, 17], [5, 6, 17, 25, 26, 28], [25, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2713


open D2713
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2713
namespace Bench.D2879
namespace D2879
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 13), (1, 2), (1, 13), (2, 3), (2, 13), (2, 14), (2, 15), (2, 16), (3, 4), (3, 16), (4, 5), (4, 16), (4, 17), (5, 6), (5, 17), (6, 7), (6, 17), (6, 18), (7, 8), (7, 18), (7, 19), (8, 9), (8, 19), (9, 10), (9, 19), (9, 20), (10, 11), (10, 12), (10, 20), (11, 12), (12, 13), (12, 20), (13, 14), (13, 20), (14, 15), (14, 19), (14, 20), (15, 16), (15, 18), (15, 19), (16, 17), (16, 18), (17, 18), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[(0, 1)], 1, [3, 33], [[2, 3, 33]]⟩,
  ⟨[], 1, [34, 36], [[33, 34, 36]]⟩,
  ⟨[(0, 3)], 2, [29, 31], [[29, 30, 32], [30, 31, 34]]⟩,
  ⟨[(0, 3)], 1, [35, 39], [[35, 36, 39]]⟩,
  ⟨[(3, 4)], 1, [7, 8], [[7, 8, 35]]⟩,
  ⟨[], 1, [9, 37], [[8, 9, 37]]⟩,
  ⟨[(3, 5)], 2, [42, 47], [[37, 38, 42], [38, 39, 47]]⟩,
  ⟨[(5, 6)], 1, [41, 46], [[41, 42, 46]]⟩,
  ⟨[(3, 7)], 2, [10, 44], [[40, 41, 44], [9, 10, 40]]⟩,
  ⟨[(0, 6), (5, 7)], 2, [26, 27], [[27, 28, 47], [26, 28, 31]]⟩,
  ⟨[(1, 6), (4, 7)], 2, [0, 4], [[0, 3, 5], [4, 5, 7]]⟩,
  ⟨[(4, 7)], 1, [24, 25], [[24, 25, 27]]⟩,
  ⟨[(3, 7)], 2, [21, 22], [[21, 23, 25], [22, 23, 46]]⟩,
  ⟨[(5, 8)], 1, [43, 45], [[43, 44, 45]]⟩,
  ⟨[(5, 8)], 2, [18, 19], [[19, 20, 45], [18, 20, 22]]⟩,
  ⟨[(5, 9)], 1, [14, 15], [[14, 15, 43]]⟩,
  ⟨[(0, 10)], 2, [6, 11], [[6, 10, 12], [11, 12, 14]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [13, 16], [[13, 15, 17], [16, 17, 19]]⟩,
  ⟨[(0, 6), (1, 4), (2, 6), (3, 5), (4, 9), (5, 10), (6, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 273, 529, 1041, 34897, 1124433, 8726609, 287647825],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [11], [], [11, 12], [], [], [], [], [2], [], [2, 3], [], [], [0], [], [0, 1], [], [], [6], [], [], [8], [], [8, 10], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26], [11, 12, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22], [20], [0, 1, 2, 3, 4, 5, 6, 7, 9, 15, 16, 17, 18, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 17, 18, 19, 20], [16], [0, 1, 2, 3, 4, 5, 7, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 9, 15, 16, 17], [2, 3, 4], [0, 1, 2, 3, 4, 5, 7], [0, 1, 5], [6, 9], [8, 10, 13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2879


open D2879
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2879
namespace Bench.D2899
namespace D2899
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (0, 15), (0, 20), (1, 2), (1, 20), (1, 21), (2, 3), (2, 21), (3, 4), (3, 19), (3, 21), (4, 5), (4, 19), (5, 6), (5, 18), (5, 19), (6, 7), (6, 12), (6, 14), (6, 18), (7, 8), (7, 14), (7, 17), (8, 9), (8, 16), (8, 17), (9, 10), (9, 16), (10, 11), (10, 15), (10, 16), (11, 15), (12, 13), (12, 14), (12, 15), (12, 18), (12, 20), (13, 14), (13, 15), (13, 16), (13, 17), (14, 17), (15, 16), (16, 17), (18, 19), (18, 20), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 36, 40], [[34, 36, 40]]⟩,
  ⟨[(0, 2)], 1, [35, 39], [[34, 35, 39]]⟩,
  ⟨[(0, 3)], 1, [41, 44], [[40, 41, 44]]⟩,
  ⟨[(0, 4)], 2, [43, 45], [[39, 42, 43], [41, 42, 45]]⟩,
  ⟨[(3, 4)], 1, [23, 24], [[23, 24, 43]]⟩,
  ⟨[(3, 4)], 2, [22, 26], [[22, 24, 27], [26, 27, 45]]⟩,
  ⟨[(1, 5)], 1, [2, 3], [[2, 3, 36]]⟩,
  ⟨[], 1, [33], [[1, 3, 33]]⟩,
  ⟨[(0, 5)], 2, [30, 32], [[30, 31, 33], [31, 32, 44]]⟩,
  ⟨[(1, 5)], 2, [25, 28], [[28, 29, 32], [25, 26, 29]]⟩,
  ⟨[(2, 5), (3, 6)], 2, [18, 19], [[18, 20, 23], [19, 20, 35]]⟩,
  ⟨[(0, 6)], 1, [4, 38], [[2, 4, 38]]⟩,
  ⟨[(0, 6)], 2, [21, 47], [[19, 21, 37], [37, 38, 47]]⟩,
  ⟨[], 1, [46, 48], [[46, 47, 48]]⟩,
  ⟨[], 1, [49, 50], [[48, 49, 50]]⟩,
  ⟨[(0, 8)], 2, [0, 7], [[6, 7, 50], [0, 4, 6]]⟩,
  ⟨[(6, 8), (7, 9)], 2, [15, 17], [[15, 16, 21], [16, 17, 46]]⟩,
  ⟨[(0, 9)], 1, [11, 12], [[11, 12, 49]]⟩,
  ⟨[(7, 9)], 2, [5, 8], [[8, 9, 12], [5, 7, 9]]⟩,
  ⟨[(0, 9), (7, 10)], 2, [10, 13], [[13, 14, 17], [10, 11, 14]]⟩,
  ⟨[(0, 6), (1, 6), (2, 7), (3, 9), (4, 10), (5, 8), (6, 8), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 17179869188, 1090849, 8, 71607585, 17081633, 75041, 2337, 16, 129],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [8], [], [], [3], [], [], [2, 3], [], [1], [], [], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [], [5], [], [14], [], [], [], [22], [], [17], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15], [21], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 28], [21, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22, 23, 24, 25, 26, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 28], [14, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 21, 22, 23, 24, 25, 26, 27, 28, 29], [22, 23], [0, 1, 6], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10], [2, 3, 4, 7, 8, 9], [2, 3, 4], [7, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2899


open D2899
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2899
namespace Bench.D2900
namespace D2900
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (0, 14), (0, 17), (1, 2), (1, 14), (1, 21), (2, 3), (2, 21), (3, 4), (3, 15), (3, 21), (4, 5), (4, 15), (5, 6), (5, 15), (5, 20), (6, 7), (6, 12), (6, 16), (6, 20), (7, 8), (7, 16), (8, 9), (8, 16), (8, 19), (9, 10), (9, 18), (9, 19), (10, 11), (10, 17), (10, 18), (11, 17), (12, 13), (12, 14), (12, 16), (12, 17), (12, 20), (13, 16), (13, 17), (13, 18), (13, 19), (14, 15), (14, 20), (14, 21), (15, 20), (15, 21), (16, 19), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [40, 41, 49], [[40, 41, 49]]⟩,
  ⟨[(0, 2)], 1, [34, 37], [[34, 37, 40]]⟩,
  ⟨[(2, 3)], 1, [36, 39], [[34, 36, 39]]⟩,
  ⟨[(1, 3)], 2, [48, 50], [[41, 42, 50], [39, 42, 48]]⟩,
  ⟨[(0, 4)], 1, [31, 32], [[31, 32, 49]]⟩,
  ⟨[(4, 5)], 1, [30, 33], [[30, 31, 33]]⟩,
  ⟨[], 1, [4], [[1, 4, 33]]⟩,
  ⟨[(2, 5)], 2, [2], [[2, 4, 37]]⟩,
  ⟨[(3, 5)], 1, [25, 26], [[25, 26, 48]]⟩,
  ⟨[(0, 5)], 2, [24, 28], [[24, 26, 29], [28, 29, 50]]⟩,
  ⟨[(1, 6)], 1, [19, 20], [[19, 20, 36]]⟩,
  ⟨[(6, 7)], 1, [21, 38], [[19, 21, 38]]⟩,
  ⟨[(3, 7)], 2, [3, 44], [[35, 38, 44], [2, 3, 35]]⟩,
  ⟨[(0, 7), (6, 8)], 2, [18, 22], [[18, 20, 23], [22, 23, 25]]⟩,
  ⟨[(3, 8)], 1, [15, 17], [[15, 17, 21]]⟩,
  ⟨[(6, 8)], 2, [16, 43], [[16, 17, 46], [43, 44, 46]]⟩,
  ⟨[(1, 8), (4, 9)], 2, [27], [[27, 28, 32]]⟩,
  ⟨[(4, 8)], 1, [45, 47], [[43, 45, 47]]⟩,
  ⟨[(0, 9)], 2, [0, 7], [[0, 3, 6], [6, 7, 45]]⟩,
  ⟨[(1, 9)], 1, [13, 14], [[13, 14, 16]]⟩,
  ⟨[(0, 9)], 2, [10, 12], [[10, 11, 14], [11, 12, 47]]⟩,
  ⟨[(1, 9)], 2, [5, 8], [[8, 9, 12], [5, 7, 9]]⟩,
  ⟨[(0, 8), (1, 9), (2, 10), (3, 9), (4, 8), (5, 6), (6, 7), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 17179869188, 8, 2337, 1090849, 16, 289711393, 71607585, 140577, 129],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [5], [], [], [1], [], [], [0, 1], [], [2], [], [2, 4], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 16], [], [11], [], [12], [], [12, 13], [], [], [], [18], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29], [], [15], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 16, 17], [21], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 16, 17, 27], [21, 28], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 26, 27], [0, 1, 3, 5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10], [5, 6], [2, 4, 9], [0, 1, 3], [12, 13, 20], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 28, 29], [18, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2900


open D2900
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2900
namespace Bench.D2930
namespace D2930
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (1, 2), (1, 12), (1, 13), (2, 3), (2, 13), (2, 14), (3, 4), (3, 14), (3, 15), (4, 5), (4, 15), (4, 16), (5, 6), (5, 16), (6, 7), (6, 16), (6, 18), (7, 8), (7, 18), (8, 9), (8, 18), (8, 19), (9, 10), (9, 19), (9, 20), (10, 11), (10, 20), (11, 12), (11, 20), (12, 13), (12, 19), (12, 20), (13, 14), (13, 17), (13, 19), (14, 15), (14, 17), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [7, 8, 35], [[7, 8, 35]]⟩,
  ⟨[(0, 2)], 1, [3, 5], [[3, 5, 7]]⟩,
  ⟨[(0, 3)], 1, [36, 39], [[35, 36, 39]]⟩,
  ⟨[(0, 4)], 1, [4, 32], [[4, 5, 32]]⟩,
  ⟨[(3, 4)], 2, [33, 45], [[36, 37, 45], [32, 33, 37]]⟩,
  ⟨[(0, 5)], 1, [38, 41], [[38, 39, 41]]⟩,
  ⟨[(1, 6)], 2, [6, 11], [[10, 11, 38], [6, 8, 10]]⟩,
  ⟨[(4, 6)], 1, [34, 47], [[33, 34, 47]]⟩,
  ⟨[(6, 7)], 1, [30, 31], [[30, 31, 34]]⟩,
  ⟨[(7, 8)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(3, 7)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(0, 7)], 1, [44, 46], [[44, 45, 46]]⟩,
  ⟨[(1, 8)], 2, [40, 43], [[42, 43, 44], [40, 41, 42]]⟩,
  ⟨[(3, 8)], 1, [28, 29], [[28, 29, 31]]⟩,
  ⟨[(6, 8)], 2, [25, 26], [[26, 27, 47], [25, 27, 29]]⟩,
  ⟨[(4, 8), (7, 9)], 2, [9, 14], [[13, 14, 40], [9, 11, 13]]⟩,
  ⟨[(1, 8), (7, 9)], 2, [22, 23], [[22, 24, 26], [23, 24, 46]]⟩,
  ⟨[(3, 9)], 1, [18, 19], [[18, 19, 43]]⟩,
  ⟨[(7, 10)], 2, [12, 15], [[12, 14, 16], [15, 16, 18]]⟩,
  ⟨[(3, 9), (7, 10)], 2, [17, 20], [[17, 19, 21], [20, 21, 23]]⟩,
  ⟨[(1, 2), (2, 5), (3, 5), (4, 5), (5, 7), (6, 9), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 33, 265, 2121, 16969, 68719476769, 561737, 17994313, 139629129],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [15], [], [], [26], [], [], [20], [], [], [8], [], [], [2], [], [2, 3], [], [], [0], [], [0, 1], [], [], [5], [], [], [10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [10, 11], [15, 24], [0, 1, 2, 3, 4, 6, 7, 8, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [26, 27], [], [0, 1, 2, 3, 4, 6, 7, 8, 12, 13, 14, 19, 20, 21, 22, 25, 26, 27], [19, 20], [25, 26, 27], [7, 8], [19, 20, 21, 25, 26, 27], [7, 8, 13, 19, 20, 21, 25, 26, 27], [2, 3, 4], [2, 3, 4, 7, 8, 12, 13, 19, 20, 21, 25, 26, 27], [0, 1, 2, 3, 4, 6, 7, 8, 12, 13, 14, 19, 20, 21, 25, 26, 27], [0, 1, 6], [5, 9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2930


open D2930
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2930
noncomputable def D2674seed1_0 := weave 18 Bench.D2674.init Bench.D2680.init
noncomputable def D2674seed1_1 := weave 18 Bench.D2712.init Bench.D2713.init
noncomputable def D2674seed1_2 := weave 18 Bench.D2879.init Bench.D2899.init
noncomputable def D2674seed1_3 := weave 18 Bench.D2900.init Bench.D2930.init
noncomputable def D2674seed2_0 := weave 19 D2674seed1_0 D2674seed1_1
noncomputable def D2674seed2_1 := weave 19 D2674seed1_2 D2674seed1_3
noncomputable def D2674seed3_0 := weave 20 D2674seed2_0 D2674seed2_1
theorem D2674v0 : Verified Wide12x3.dims Wide12x3.wires D2674seed3_0 0 D2674seed3_0 := start _ _ _
theorem D2674ck6 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 6 D2674seed3_0 = true := by decide +kernel
theorem D2674v6 : Verified Wide12x3.dims Wide12x3.wires D2674seed3_0 6 (validMask Wide12x3.dims) := chunk_verified (n:=6) Wide12x3.good Wide12x3.perm D2674v0 D2674ck6
theorem D2674split3_0 : Full Wide12x2.dims Wide12x2.wires D2674seed2_0 6 ∧ Full Wide12x2.dims Wide12x2.wires D2674seed2_1 6 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D2674v6
theorem D2674split2_0 : Full Wide12x1.dims Wide12x1.wires D2674seed1_0 6 ∧ Full Wide12x1.dims Wide12x1.wires D2674seed1_1 6 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2674split3_0.1
theorem D2674split2_1 : Full Wide12x1.dims Wide12x1.wires D2674seed1_2 6 ∧ Full Wide12x1.dims Wide12x1.wires D2674seed1_3 6 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2674split3_0.2
theorem D2674split1_0 : Full gs net Bench.D2674.init 6 ∧ Full gs net Bench.D2680.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2674split2_0.1
theorem D2674split1_1 : Full gs net Bench.D2712.init 6 ∧ Full gs net Bench.D2713.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2674split2_0.2
theorem D2674split1_2 : Full gs net Bench.D2879.init 6 ∧ Full gs net Bench.D2899.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2674split2_1.1
theorem D2674split1_3 : Full gs net Bench.D2900.init 6 ∧ Full gs net Bench.D2930.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2674split2_1.2
theorem Bench.D2674.result : Certified Bench.D2674.D2674.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2674.program_ok routing D2674split1_0.1
#print axioms Bench.D2674.result
theorem Bench.D2680.result : Certified Bench.D2680.D2680.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2680.program_ok routing D2674split1_0.2
#print axioms Bench.D2680.result
theorem Bench.D2712.result : Certified Bench.D2712.D2712.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2712.program_ok routing D2674split1_1.1
#print axioms Bench.D2712.result
theorem Bench.D2713.result : Certified Bench.D2713.D2713.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2713.program_ok routing D2674split1_1.2
#print axioms Bench.D2713.result
theorem Bench.D2879.result : Certified Bench.D2879.D2879.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2879.program_ok routing D2674split1_2.1
#print axioms Bench.D2879.result
theorem Bench.D2899.result : Certified Bench.D2899.D2899.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2899.program_ok routing D2674split1_2.2
#print axioms Bench.D2899.result
theorem Bench.D2900.result : Certified Bench.D2900.D2900.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2900.program_ok routing D2674split1_3.1
#print axioms Bench.D2900.result
theorem Bench.D2930.result : Certified Bench.D2930.D2930.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2930.program_ok routing D2674split1_3.2
#print axioms Bench.D2930.result
