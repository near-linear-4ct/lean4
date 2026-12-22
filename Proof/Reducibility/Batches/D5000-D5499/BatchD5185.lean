import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D5185
namespace D5185
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 14), (1, 15), (1, 19), (2, 3), (2, 14), (3, 4), (3, 13), (3, 14), (4, 5), (4, 13), (5, 6), (5, 12), (5, 13), (6, 7), (6, 12), (6, 18), (7, 8), (7, 18), (8, 9), (8, 18), (8, 21), (9, 10), (9, 21), (10, 11), (10, 20), (10, 21), (11, 16), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (15, 16), (15, 19), (16, 17), (16, 19), (16, 20), (17, 18), (17, 20), (17, 21), (18, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 44], [[30, 31, 44]]⟩,
  ⟨[(0, 2)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[(0, 2)], 2, [5, 41], [[5, 6, 42], [41, 42, 44]]⟩,
  ⟨[(1, 3)], 1, [32, 45], [[30, 32, 45]]⟩,
  ⟨[], 1, [43, 47], [[43, 45, 47]]⟩,
  ⟨[], 1, [48, 50], [[47, 48, 50]]⟩,
  ⟨[(3, 5)], 2, [27, 29], [[28, 29, 50], [27, 28, 32]]⟩,
  ⟨[(3, 6)], 1, [46, 49], [[46, 48, 49]]⟩,
  ⟨[(4, 7)], 2, [36, 38], [[36, 37, 43], [37, 38, 46]]⟩,
  ⟨[(1, 7)], 2, [35], [[35, 36, 41]]⟩,
  ⟨[(2, 5)], 2, [4, 34], [[4, 5, 40], [34, 35, 40]]⟩,
  ⟨[(3, 6)], 1, [25, 26], [[25, 26, 29]]⟩,
  ⟨[(4, 6)], 2, [22, 23], [[23, 24, 49], [22, 24, 26]]⟩,
  ⟨[(3, 7)], 1, [33, 39], [[33, 34, 39]]⟩,
  ⟨[(7, 8)], 1, [15, 16], [[15, 16, 33]]⟩,
  ⟨[(1, 9)], 2, [14, 19], [[18, 19, 38], [14, 15, 18]]⟩,
  ⟨[(3, 8)], 2, [17, 20], [[17, 19, 21], [20, 21, 23]]⟩,
  ⟨[(5, 9)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(7, 9)], 2, [7, 10], [[7, 8, 11], [10, 11, 39]]⟩,
  ⟨[(1, 9)], 2, [9, 12], [[12, 13, 16], [9, 10, 13]]⟩,
  ⟨[(1, 7), (2, 7), (3, 9), (4, 10), (5, 9), (6, 8), (7, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37513, 1161, 17, 33, 1246909065, 137438990985, 545417, 4, 307384969, 17977993],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [27], [], [4], [], [], [2, 4], [], [1], [], [], [0, 1], [], [8], [], [], [5], [], [5, 6], [], [], [12], [], [], [12, 13], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [21], [0, 1, 9], [0, 1, 2, 3, 4, 9, 10], [0, 1, 2, 3, 4, 9, 10, 14, 15], [5, 6, 7, 8, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24], [], [7, 8], [2, 3, 4], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [25, 27], [5, 6, 7, 8, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [21, 24], [7, 8, 18], [5, 6, 7, 8, 11, 12, 13, 18, 19, 20, 22], [5, 6, 7, 8, 11, 18, 19], [5, 6, 11], [12, 13, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5185


open D5185
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5185
namespace Bench.D5186
namespace D5186
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 15), (1, 16), (1, 20), (2, 3), (2, 15), (2, 19), (3, 4), (3, 19), (4, 5), (4, 18), (4, 19), (5, 6), (5, 13), (5, 18), (6, 7), (6, 12), (6, 13), (7, 8), (7, 12), (8, 9), (8, 12), (8, 17), (9, 10), (9, 17), (9, 21), (10, 11), (10, 21), (11, 20), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 18), (14, 15), (14, 18), (14, 19), (15, 16), (15, 19), (16, 17), (16, 20), (17, 20), (17, 21), (18, 19), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 38], [[33, 34, 38]]⟩,
  ⟨[], 1, [39, 41], [[38, 39, 41]]⟩,
  ⟨[(1, 3)], 1, [35, 40], [[34, 35, 40]]⟩,
  ⟨[(1, 3)], 2, [44, 49], [[41, 42, 49], [40, 42, 44]]⟩,
  ⟨[(2, 4)], 1, [16, 17], [[16, 17, 39]]⟩,
  ⟨[(0, 5)], 2, [15, 19], [[19, 20, 33], [15, 16, 20]]⟩,
  ⟨[(3, 5)], 1, [8, 9], [[8, 9, 44]]⟩,
  ⟨[(1, 6)], 1, [36, 43], [[35, 36, 43]]⟩,
  ⟨[(5, 6)], 2, [3, 5], [[3, 4, 8], [4, 5, 43]]⟩,
  ⟨[], 1, [6, 46], [[5, 6, 46]]⟩,
  ⟨[(5, 7)], 2, [37, 47], [[36, 37, 45], [45, 46, 47]]⟩,
  ⟨[(3, 8)], 1, [18, 22], [[18, 19, 22]]⟩,
  ⟨[(7, 8)], 2, [21, 25], [[24, 25, 37], [21, 22, 24]]⟩,
  ⟨[(0, 8), (2, 9)], 2, [12, 14], [[12, 13, 17], [13, 14, 49]]⟩,
  ⟨[(2, 9)], 1, [23, 27], [[23, 25, 27]]⟩,
  ⟨[(3, 9)], 2, [28, 50], [[27, 28, 48], [47, 48, 50]]⟩,
  ⟨[(5, 10)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(5, 10)], 2, [32], [[31, 32, 50]]⟩,
  ⟨[], 2, [26, 29], [[29, 30, 32], [26, 28, 30]]⟩,
  ⟨[(1, 9), (2, 10)], 2, [7, 10], [[7, 9, 11], [10, 11, 14]]⟩,
  ⟨[(0, 5), (1, 6), (2, 9), (3, 10), (4, 8), (5, 8), (6, 7), (7, 8), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[562313, 70793, 17180431497, 17, 33, 35951753, 9353, 521, 4, 279221385],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [6], [], [18], [], [], [0], [], [], [0, 1], [], [], [10], [], [], [23], [], [14], [], [13, 14], [], [], [9], [], [], [3], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3], [22, 23], [], [0, 1, 10, 11, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 10, 11, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [12, 13, 14], [22, 23, 29], [10, 24], [0, 1, 10, 11, 18, 21, 22, 23, 24, 25, 26, 28, 29], [10, 22, 23, 24, 28, 29], [0, 1, 10, 11, 22, 23, 24, 25, 28, 29], [19], [18, 21], [0, 1, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [6, 17], [0, 1, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [7, 9], [0, 1, 11], [0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5186


open D5186
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5186
namespace Bench.D5494
namespace D5494
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 19), (0, 20), (0, 21), (1, 2), (1, 19), (2, 3), (2, 13), (2, 15), (2, 19), (3, 4), (3, 15), (3, 17), (4, 5), (4, 17), (5, 6), (5, 12), (5, 17), (6, 7), (6, 12), (7, 8), (7, 12), (7, 16), (8, 9), (8, 16), (9, 10), (9, 14), (9, 16), (10, 11), (10, 14), (10, 18), (10, 21), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 15), (13, 18), (13, 19), (13, 20), (14, 16), (14, 18), (15, 17), (18, 20), (18, 21), (19, 20), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 33], [[1, 4, 33]]⟩,
  ⟨[(0, 1)], 1, [3, 50], [[3, 4, 50]]⟩,
  ⟨[], 1, [47, 48], [[47, 48, 50]]⟩,
  ⟨[(0, 2)], 2, [29, 31], [[31, 32, 48], [29, 32, 33]]⟩,
  ⟨[(0, 3)], 1, [41, 43], [[41, 43, 47]]⟩,
  ⟨[(0, 4)], 2, [30, 39], [[30, 31, 45], [39, 41, 45]]⟩,
  ⟨[(3, 4)], 1, [26, 27], [[26, 27, 30]]⟩,
  ⟨[], 1, [28, 44], [[27, 28, 44]]⟩,
  ⟨[(3, 5)], 2, [34, 37], [[35, 37, 44], [34, 35, 39]]⟩,
  ⟨[(0, 5), (1, 6)], 2, [2, 42], [[42, 43, 49], [2, 3, 49]]⟩,
  ⟨[], 1, [8, 10], [[8, 10, 42]]⟩,
  ⟨[(0, 7)], 2, [9, 36], [[8, 9, 40], [34, 36, 40]]⟩,
  ⟨[(0, 6), (5, 7)], 2, [0, 5], [[5, 6, 10], [0, 2, 6]]⟩,
  ⟨[(0, 7)], 1, [7, 12], [[7, 9, 12]]⟩,
  ⟨[(5, 7)], 2, [13, 38], [[12, 13, 46], [36, 38, 46]]⟩,
  ⟨[(1, 8)], 1, [22, 23], [[22, 23, 37]]⟩,
  ⟨[(3, 8)], 2, [21, 24], [[21, 23, 25], [24, 25, 28]]⟩,
  ⟨[(7, 9)], 1, [11, 15], [[11, 13, 15]]⟩,
  ⟨[(1, 9)], 2, [14, 17], [[17, 18, 38], [14, 15, 18]]⟩,
  ⟨[(3, 9)], 2, [16, 19], [[16, 17, 20], [19, 20, 22]]⟩,
  ⟨[(0, 6), (1, 6), (2, 5), (3, 6), (4, 6), (5, 9), (6, 10), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[149665, 289, 153700513, 545, 8997025, 8353, 2234075297, 4, 8, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [12], [], [], [], [11, 12], [], [10], [], [], [4], [], [], [3, 4], [], [0], [], [0, 1], [], [], [5], [], [], [5, 6], [], [21], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [2, 3, 4, 8, 9, 10, 13, 14], [0, 1, 5, 6, 7, 18, 20], [2, 3, 4, 8, 9, 10], [0, 1, 7], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 18, 19, 20], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 18, 19, 20, 21, 22, 23], [11, 12, 15], [11, 12, 15, 16, 17], [5, 6, 20], [21, 22], [8, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28], [17], [28]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5494


open D5494
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5494
namespace Bench.D5573
namespace D5573
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 16), (1, 2), (1, 15), (1, 16), (2, 3), (2, 14), (2, 15), (3, 4), (3, 14), (3, 19), (4, 5), (4, 19), (5, 6), (5, 13), (5, 19), (6, 7), (6, 12), (6, 13), (7, 8), (7, 12), (7, 18), (8, 9), (8, 18), (9, 10), (9, 18), (9, 21), (10, 11), (10, 20), (10, 21), (11, 16), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 19), (14, 15), (14, 19), (15, 16), (16, 17), (16, 20), (17, 18), (17, 20), (17, 21), (18, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [7, 8, 41], [[7, 8, 41]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 41]]⟩,
  ⟨[(1, 3)], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[(1, 3)], 2, [5, 36], [[4, 5, 43], [35, 36, 43]]⟩,
  ⟨[], 1, [37, 44], [[36, 37, 44]]⟩,
  ⟨[(4, 5)], 1, [38, 46], [[37, 38, 46]]⟩,
  ⟨[(4, 6)], 1, [45, 47], [[44, 45, 47]]⟩,
  ⟨[(4, 6)], 2, [49, 50], [[46, 48, 49], [47, 48, 50]]⟩,
  ⟨[(4, 7)], 1, [31, 32], [[31, 32, 45]]⟩,
  ⟨[(4, 7)], 2, [28, 30], [[29, 30, 50], [28, 29, 32]]⟩,
  ⟨[(6, 7)], 2, [25, 26], [[25, 27, 30], [26, 27, 49]]⟩,
  ⟨[(4, 8)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(3, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(5, 7)], 1, [21, 22], [[21, 22, 38]]⟩,
  ⟨[(4, 7)], 2, [20, 23], [[20, 22, 24], [23, 24, 26]]⟩,
  ⟨[(2, 8)], 1, [33, 39], [[33, 34, 39]]⟩,
  ⟨[(4, 9)], 2, [17, 19], [[18, 19, 33], [17, 18, 21]]⟩,
  ⟨[(4, 9)], 1, [40, 42], [[39, 40, 42]]⟩,
  ⟨[(0, 9)], 2, [6, 11], [[10, 11, 42], [6, 7, 10]]⟩,
  ⟨[], 1, [9, 13], [[9, 11, 13]]⟩,
  ⟨[(0, 10)], 2, [12, 15], [[12, 13, 16], [15, 16, 40]]⟩,
  ⟨[(4, 10)], 2, [14], [[14, 15, 19]]⟩,
  ⟨[(0, 5), (2, 9), (3, 5), (5, 10), (6, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[283209, 37449, 137, 17, 4, 137439236681, 4346441, 2121, 580014665, 143807049],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [13], [], [], [27], [], [5], [], [], [3], [], [], [1, 3], [], [], [0], [], [8], [], [], [10], [], [10, 11], [], [], [], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [18], [0, 7], [0, 1, 2, 3, 4, 5, 6, 7, 9], [0, 1, 2, 3, 4, 5, 6, 7, 9, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 9, 13, 25, 26, 27, 28, 29], [], [8, 12], [1, 2, 3, 4, 5, 6], [1, 2, 3], [27, 29], [4, 5], [13, 25], [0, 1, 2, 3, 4, 5, 6, 7, 9, 13, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [8, 12, 23], [8, 10, 11, 12, 15, 16, 17, 20, 21, 23], [8, 10, 11, 12, 16, 20, 23], [10, 11, 16], [15, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5573


open D5573
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5573
namespace Bench.D5574
namespace D5574
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (0, 14), (1, 2), (1, 14), (1, 15), (2, 3), (2, 15), (3, 4), (3, 13), (3, 15), (4, 5), (4, 13), (5, 6), (5, 13), (5, 18), (6, 7), (6, 18), (7, 8), (7, 16), (7, 18), (7, 21), (8, 9), (8, 21), (9, 10), (9, 20), (9, 21), (10, 11), (10, 19), (10, 20), (11, 12), (11, 19), (12, 13), (12, 14), (12, 16), (12, 17), (12, 19), (13, 14), (13, 15), (13, 16), (13, 18), (14, 15), (16, 17), (16, 18), (16, 21), (17, 19), (17, 20), (17, 21), (19, 20), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [31, 32, 37], [[31, 32, 37]]⟩,
  ⟨[(1, 2)], 1, [28, 29], [[28, 29, 32]]⟩,
  ⟨[], 1, [30, 49], [[29, 30, 49]]⟩,
  ⟨[(1, 3)], 2, [36, 47], [[36, 37, 46], [46, 47, 49]]⟩,
  ⟨[], 1, [48, 50], [[47, 48, 50]]⟩,
  ⟨[(3, 5)], 2, [35, 45], [[35, 36, 43], [43, 45, 48]]⟩,
  ⟨[(0, 5)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[], 1, [3, 34], [[2, 3, 34]]⟩,
  ⟨[(4, 5)], 2, [38, 40], [[33, 34, 38], [33, 35, 40]]⟩,
  ⟨[], 1, [41, 44], [[40, 41, 44]]⟩,
  ⟨[(0, 6)], 2, [21, 22], [[20, 21, 44], [20, 22, 45]]⟩,
  ⟨[(1, 6), (3, 7)], 2, [25, 27], [[26, 27, 50], [25, 26, 30]]⟩,
  ⟨[(3, 6)], 2, [19, 23], [[23, 24, 27], [19, 22, 24]]⟩,
  ⟨[(5, 7)], 1, [39, 42], [[38, 39, 42]]⟩,
  ⟨[(4, 7)], 2, [0, 6], [[0, 3, 5], [5, 6, 42]]⟩,
  ⟨[(1, 8)], 1, [17, 18], [[17, 18, 21]]⟩,
  ⟨[(0, 8)], 2, [14, 15], [[14, 16, 18], [15, 16, 41]]⟩,
  ⟨[(1, 9)], 1, [4, 8], [[4, 6, 8]]⟩,
  ⟨[(4, 9)], 2, [7, 10], [[7, 8, 11], [10, 11, 39]]⟩,
  ⟨[(1, 9)], 2, [9, 12], [[12, 13, 15], [9, 10, 13]]⟩,
  ⟨[(0, 7), (1, 4), (2, 4), (3, 9), (4, 10), (5, 8), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 1169, 8, 65, 1200785, 68719476740, 70289, 579490449, 76173969, 4346513],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [8], [], [], [4], [], [], [2, 4], [], [1], [], [0, 1], [], [], [5], [], [], [5, 7], [], [], [12], [], [], [11, 12], [], [], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29], [28], [2, 3, 4, 8, 9, 10, 18, 20], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 17, 18, 19, 20], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27], [2, 3, 4, 8, 9, 10], [2, 3, 4], [0, 1, 5, 6, 7, 15, 17], [0, 1, 6], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 17, 18, 19, 20, 22], [5, 7, 15], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 18, 19, 20, 22, 23], [14, 27], [11, 12, 13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5574


open D5574
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5574
namespace Bench.D5576
namespace D5576
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 16), (0, 21), (1, 2), (1, 21), (2, 3), (2, 13), (2, 21), (3, 4), (3, 13), (3, 20), (4, 5), (4, 20), (5, 6), (5, 14), (5, 20), (6, 7), (6, 14), (7, 8), (7, 14), (7, 17), (8, 9), (8, 17), (8, 18), (9, 10), (9, 18), (9, 19), (10, 11), (10, 19), (11, 12), (11, 16), (11, 19), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (13, 15), (13, 20), (13, 21), (14, 15), (14, 17), (14, 20), (15, 16), (15, 21), (16, 21), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [3, 48], [[2, 3, 48]]⟩,
  ⟨[], 1, [46, 47], [[46, 47, 48]]⟩,
  ⟨[(0, 3)], 2, [30, 34], [[30, 31, 35], [34, 35, 46]]⟩,
  ⟨[], 1, [33, 43], [[33, 34, 43]]⟩,
  ⟨[(3, 4)], 1, [36, 44], [[33, 36, 44]]⟩,
  ⟨[(4, 5)], 1, [37, 49], [[36, 37, 49]]⟩,
  ⟨[(2, 6)], 2, [32, 50], [[37, 38, 50], [30, 32, 38]]⟩,
  ⟨[(2, 6)], 1, [23, 24], [[23, 24, 49]]⟩,
  ⟨[(4, 7)], 2, [19, 20], [[19, 21, 23], [20, 21, 44]]⟩,
  ⟨[(0, 6), (3, 7)], 2, [39, 42], [[40, 42, 47], [39, 40, 43]]⟩,
  ⟨[(2, 6), (4, 7)], 2, [22, 27], [[22, 24, 26], [26, 27, 50]]⟩,
  ⟨[(1, 7)], 1, [0, 5], [[0, 3, 5]]⟩,
  ⟨[(4, 7)], 2, [4, 7], [[7, 8, 42], [4, 5, 8]]⟩,
  ⟨[], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(2, 8)], 2, [11, 45], [[10, 11, 41], [39, 41, 45]]⟩,
  ⟨[(1, 8), (5, 9)], 2, [25, 28], [[28, 29, 32], [25, 27, 29]]⟩,
  ⟨[(5, 9)], 1, [15, 16], [[15, 16, 45]]⟩,
  ⟨[(1, 9)], 2, [9, 12], [[12, 13, 16], [9, 11, 13]]⟩,
  ⟨[(1, 9), (3, 10)], 2, [14, 17], [[17, 18, 20], [14, 15, 18]]⟩,
  ⟨[(0, 4), (1, 7), (3, 7), (4, 7), (5, 9), (6, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1380602449, 145, 37457, 18560471633, 4, 2249297, 17453649, 139088465, 2129, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [12], [], [], [11, 12], [], [9], [], [], [3], [], [], [2, 3], [], [1], [], [0, 1], [], [], [17], [], [], [13], [], [], [6], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [5, 6], [0, 1, 5, 6, 13, 14, 17, 18, 19, 20, 21, 22, 23], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28], [5, 6, 13, 14, 17, 19, 20, 21, 22], [5, 6, 13, 14, 20, 21], [5, 6, 21], [2, 3, 4, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], [7, 9], [10, 11, 12], [0, 1, 5, 6, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 18], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [28], [17, 19], [13, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5576


open D5576
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5576
namespace Bench.D5577
namespace D5577
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (0, 20), (1, 2), (1, 12), (2, 3), (2, 12), (2, 14), (3, 4), (3, 14), (3, 15), (4, 5), (4, 15), (4, 17), (5, 6), (5, 17), (5, 21), (6, 7), (6, 21), (7, 8), (7, 13), (7, 21), (8, 9), (8, 13), (8, 18), (9, 10), (9, 18), (9, 19), (10, 11), (10, 19), (10, 20), (11, 20), (12, 13), (12, 14), (12, 18), (12, 19), (12, 20), (13, 14), (13, 16), (13, 18), (13, 21), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 21), (17, 21), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 35, 40], [[33, 35, 40]]⟩,
  ⟨[(1, 2)], 1, [36, 49], [[35, 36, 49]]⟩,
  ⟨[(1, 3)], 1, [24, 25], [[24, 25, 40]]⟩,
  ⟨[(1, 3)], 2, [23, 28], [[23, 25, 27], [27, 28, 49]]⟩,
  ⟨[], 1, [26, 30], [[26, 28, 30]]⟩,
  ⟨[(2, 4)], 2, [31, 37], [[36, 37, 50], [30, 31, 50]]⟩,
  ⟨[(1, 5)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[], 1, [22, 41], [[21, 22, 41]]⟩,
  ⟨[], 1, [39, 47], [[39, 41, 47]]⟩,
  ⟨[(0, 8)], 2, [34, 43], [[38, 39, 43], [33, 34, 38]]⟩,
  ⟨[(0, 8)], 1, [46, 48], [[46, 47, 48]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 48]]⟩,
  ⟨[(6, 9)], 2, [15, 18], [[15, 17, 19], [18, 19, 22]]⟩,
  ⟨[(1, 10)], 1, [2, 3], [[2, 3, 37]]⟩,
  ⟨[], 1, [32], [[1, 3, 32]]⟩,
  ⟨[(4, 10)], 2, [29], [[29, 31, 32]]⟩,
  ⟨[(0, 9), (8, 10)], 2, [42, 45], [[44, 45, 46], [42, 43, 44]]⟩,
  ⟨[(6, 9)], 2, [12, 13], [[13, 14, 45], [12, 14, 16]]⟩,
  ⟨[(6, 9)], 2, [9, 10], [[10, 11, 42], [9, 11, 13]]⟩,
  ⟨[(7, 9)], 2, [6, 7], [[6, 8, 10], [7, 8, 34]]⟩,
  ⟨[(4, 9)], 2, [0, 4], [[4, 5, 7], [0, 2, 5]]⟩,
  ⟨[(0, 9), (1, 10), (2, 4), (3, 7), (4, 6), (5, 9), (6, 10), (7, 9), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 2396753, 273, 2129, 549758210641, 16977, 34902609, 278172241, 8, 135761],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [1], [], [0, 1], [], [], [2], [], [], [5], [], [], [7], [], [], [13], [], [], [13, 14], [], [21], [], [], [25], [], [], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20], [0, 1, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 27, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 28, 29], [12], [2, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 19, 20], [], [21, 27], [13, 14, 20], [2, 4], [2, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 19, 20], [5, 6, 7, 8, 13, 14, 15, 16, 19, 20], [5, 6], [7, 13, 14, 15, 16, 19, 20], [13, 14, 19, 20], [7, 15], [25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5577


open D5577
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5577
namespace Bench.D5578
namespace D5578
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 12), (1, 18), (2, 3), (2, 12), (2, 13), (3, 4), (3, 13), (4, 5), (4, 13), (4, 14), (5, 6), (5, 14), (6, 7), (6, 14), (6, 15), (7, 8), (7, 15), (7, 16), (8, 9), (8, 16), (8, 21), (9, 10), (9, 21), (10, 11), (10, 19), (10, 20), (10, 21), (11, 18), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (15, 16), (16, 17), (16, 19), (16, 21), (17, 18), (17, 19), (17, 20), (18, 20), (19, 20), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [28, 30, 50], [[28, 30, 50]]⟩,
  ⟨[], 1, [43, 44], [[43, 44, 50]]⟩,
  ⟨[(2, 3)], 1, [42, 46], [[42, 43, 46]]⟩,
  ⟨[(0, 3)], 2, [29, 47], [[28, 29, 49], [46, 47, 49]]⟩,
  ⟨[(1, 4)], 1, [25, 26], [[25, 26, 30]]⟩,
  ⟨[(2, 4)], 2, [22, 23], [[22, 24, 26], [23, 24, 44]]⟩,
  ⟨[(1, 5)], 1, [45, 48], [[45, 47, 48]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 48]]⟩,
  ⟨[(6, 7)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(5, 7)], 2, [4, 37], [[37, 38, 45], [4, 5, 38]]⟩,
  ⟨[(0, 7)], 2, [36], [[36, 37, 42]]⟩,
  ⟨[(3, 7)], 2, [27], [[27, 29, 32]]⟩,
  ⟨[(1, 6)], 1, [19, 21], [[19, 21, 23]]⟩,
  ⟨[(3, 6)], 2, [20, 35], [[20, 21, 41], [35, 36, 41]]⟩,
  ⟨[(6, 7)], 1, [16, 18], [[16, 18, 20]]⟩,
  ⟨[(6, 7)], 2, [17, 34], [[17, 18, 40], [34, 35, 40]]⟩,
  ⟨[(0, 8)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(0, 8)], 2, [8, 39], [[7, 8, 33], [33, 34, 39]]⟩,
  ⟨[(8, 9)], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[(8, 9)], 2, [9, 13], [[9, 10, 12], [12, 13, 39]]⟩,
  ⟨[(7, 9)], 2, [11, 14], [[11, 13, 15], [14, 15, 17]]⟩,
  ⟨[(0, 5), (1, 5), (2, 8), (3, 7), (4, 9), (5, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 265, 8777, 281161, 2181705, 137438953489, 4, 306793033, 575228489, 17386057],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [18], [], [7], [], [], [4], [], [2, 4], [], [], [0], [], [0, 1], [], [], [10], [], [], [13], [], [], [22], [], [], [], [22, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [14], [5, 7], [2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [], [17, 18], [2, 3, 4], [0, 1, 8], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15], [13, 22, 23, 24, 28, 29], [13, 23], [16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 22, 23, 24, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29], [25], [22, 24, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5578


open D5578
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5578
noncomputable def D5185seed1_0 := weave 18 Bench.D5185.init Bench.D5186.init
noncomputable def D5185seed1_1 := weave 18 Bench.D5494.init Bench.D5573.init
noncomputable def D5185seed1_2 := weave 18 Bench.D5574.init Bench.D5576.init
noncomputable def D5185seed1_3 := weave 18 Bench.D5577.init Bench.D5578.init
noncomputable def D5185seed2_0 := weave 19 D5185seed1_0 D5185seed1_1
noncomputable def D5185seed2_1 := weave 19 D5185seed1_2 D5185seed1_3
noncomputable def D5185seed3_0 := weave 20 D5185seed2_0 D5185seed2_1
theorem D5185v0 : Verified Wide12x3.dims Wide12x3.wires D5185seed3_0 0 D5185seed3_0 := start _ _ _
theorem D5185ck6 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 6 D5185seed3_0 = true := by decide +kernel
theorem D5185v6 : Verified Wide12x3.dims Wide12x3.wires D5185seed3_0 6 (validMask Wide12x3.dims) := chunk_verified (n:=6) Wide12x3.good Wide12x3.perm D5185v0 D5185ck6
theorem D5185split3_0 : Full Wide12x2.dims Wide12x2.wires D5185seed2_0 6 ∧ Full Wide12x2.dims Wide12x2.wires D5185seed2_1 6 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D5185v6
theorem D5185split2_0 : Full Wide12x1.dims Wide12x1.wires D5185seed1_0 6 ∧ Full Wide12x1.dims Wide12x1.wires D5185seed1_1 6 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D5185split3_0.1
theorem D5185split2_1 : Full Wide12x1.dims Wide12x1.wires D5185seed1_2 6 ∧ Full Wide12x1.dims Wide12x1.wires D5185seed1_3 6 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D5185split3_0.2
theorem D5185split1_0 : Full gs net Bench.D5185.init 6 ∧ Full gs net Bench.D5186.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5185split2_0.1
theorem D5185split1_1 : Full gs net Bench.D5494.init 6 ∧ Full gs net Bench.D5573.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5185split2_0.2
theorem D5185split1_2 : Full gs net Bench.D5574.init 6 ∧ Full gs net Bench.D5576.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5185split2_1.1
theorem D5185split1_3 : Full gs net Bench.D5577.init 6 ∧ Full gs net Bench.D5578.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5185split2_1.2
theorem Bench.D5185.result : Certified Bench.D5185.D5185.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5185.program_ok routing D5185split1_0.1
#print axioms Bench.D5185.result
theorem Bench.D5186.result : Certified Bench.D5186.D5186.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5186.program_ok routing D5185split1_0.2
#print axioms Bench.D5186.result
theorem Bench.D5494.result : Certified Bench.D5494.D5494.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5494.program_ok routing D5185split1_1.1
#print axioms Bench.D5494.result
theorem Bench.D5573.result : Certified Bench.D5573.D5573.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5573.program_ok routing D5185split1_1.2
#print axioms Bench.D5573.result
theorem Bench.D5574.result : Certified Bench.D5574.D5574.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5574.program_ok routing D5185split1_2.1
#print axioms Bench.D5574.result
theorem Bench.D5576.result : Certified Bench.D5576.D5576.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5576.program_ok routing D5185split1_2.2
#print axioms Bench.D5576.result
theorem Bench.D5577.result : Certified Bench.D5577.D5577.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5577.program_ok routing D5185split1_3.1
#print axioms Bench.D5577.result
theorem Bench.D5578.result : Certified Bench.D5578.D5578.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5578.program_ok routing D5185split1_3.2
#print axioms Bench.D5578.result
