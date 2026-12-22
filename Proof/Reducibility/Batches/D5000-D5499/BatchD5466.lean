import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D5466
namespace D5466
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 16), (0, 18), (1, 2), (1, 16), (1, 21), (2, 3), (2, 21), (3, 4), (3, 20), (3, 21), (4, 5), (4, 19), (4, 20), (5, 6), (5, 12), (5, 14), (5, 19), (6, 7), (6, 14), (6, 15), (7, 8), (7, 15), (8, 9), (8, 13), (8, 15), (9, 10), (9, 12), (9, 13), (9, 17), (10, 11), (10, 17), (10, 18), (11, 18), (12, 13), (12, 14), (12, 16), (12, 17), (12, 19), (13, 14), (13, 15), (14, 15), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (17, 18), (19, 20), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 34], [[1, 3, 34]]⟩,
  ⟨[(0, 1)], 1, [2, 44], [[2, 3, 44]]⟩,
  ⟨[], 1, [43, 48], [[43, 44, 48]]⟩,
  ⟨[(0, 2)], 2, [31, 32], [[31, 33, 34], [32, 33, 48]]⟩,
  ⟨[(1, 3)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [6, 47], [[5, 6, 47]]⟩,
  ⟨[], 1, [46, 50], [[46, 47, 50]]⟩,
  ⟨[(0, 6)], 1, [37, 38], [[37, 38, 43]]⟩,
  ⟨[(5, 7)], 2, [39, 49], [[45, 46, 49], [37, 39, 45]]⟩,
  ⟨[], 1, [13, 14], [[13, 14, 49]]⟩,
  ⟨[(0, 7)], 2, [9, 11], [[9, 10, 14], [10, 11, 50]]⟩,
  ⟨[(1, 7), (5, 8)], 2, [27, 28], [[27, 30, 32], [28, 30, 38]]⟩,
  ⟨[(4, 7), (5, 8)], 2, [4, 7], [[7, 8, 11], [4, 6, 8]]⟩,
  ⟨[(0, 7), (6, 8)], 2, [12, 16], [[16, 18, 39], [12, 13, 18]]⟩,
  ⟨[], 1, [17, 36], [[16, 17, 36]]⟩,
  ⟨[(5, 8)], 2, [29, 40], [[35, 36, 40], [28, 29, 35]]⟩,
  ⟨[], 1, [41, 42], [[40, 41, 42]]⟩,
  ⟨[(5, 9)], 2, [15, 21], [[20, 21, 42], [15, 17, 20]]⟩,
  ⟨[(5, 9), (8, 10)], 2, [24, 26], [[24, 25, 29], [25, 26, 41]]⟩,
  ⟨[(8, 9)], 2, [19, 22], [[22, 23, 26], [19, 21, 23]]⟩,
  ⟨[(0, 3), (1, 3), (2, 6), (4, 7), (6, 9), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[70289, 38310545, 135825, 2134673, 4, 1095275153, 8, 8849, 1169, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [24], [], [], [13], [], [], [12, 13], [], [], [16], [], [], [], [11], [], [5], [], [], [1], [], [], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [2], [], [], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [0, 1, 3, 4, 5, 6, 7, 9], [9], [10, 11, 12, 13, 16, 17, 18, 19, 20, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15], [10, 11], [0, 1, 3, 4, 5, 6], [0, 1, 3], [4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [28], [12, 13, 16, 17, 18, 19, 22, 23, 24], [12, 13, 17, 22, 23, 24], [23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28], [16, 18], [12, 13, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5466


open D5466
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5466
namespace Bench.D5467
namespace D5467
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 13), (1, 19), (2, 3), (2, 12), (2, 13), (2, 18), (3, 4), (3, 18), (4, 5), (4, 17), (4, 18), (5, 6), (5, 17), (5, 21), (6, 7), (6, 21), (7, 8), (7, 20), (7, 21), (8, 9), (8, 15), (8, 16), (8, 20), (9, 10), (9, 15), (10, 11), (10, 12), (10, 14), (10, 15), (11, 14), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 19), (14, 19), (15, 16), (16, 17), (16, 20), (17, 18), (17, 20), (17, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 34], [[1, 2, 34]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 1, [33, 43], [[33, 34, 43]]⟩,
  ⟨[(0, 2)], 2, [4, 41], [[4, 5, 42], [41, 42, 43]]⟩,
  ⟨[(0, 3)], 1, [29, 31], [[29, 31, 33]]⟩,
  ⟨[(0, 3)], 2, [30, 35], [[35, 36, 41], [30, 31, 36]]⟩,
  ⟨[(3, 4)], 1, [32, 37], [[30, 32, 37]]⟩,
  ⟨[], 1, [38, 44], [[37, 38, 44]]⟩,
  ⟨[(5, 6)], 1, [39, 45], [[38, 39, 45]]⟩,
  ⟨[(3, 7)], 1, [7, 8], [[7, 8, 35]]⟩,
  ⟨[(6, 8)], 2, [9, 47], [[7, 9, 40], [39, 40, 47]]⟩,
  ⟨[(5, 8)], 1, [24, 25], [[24, 25, 44]]⟩,
  ⟨[(3, 8)], 2, [26, 48], [[45, 46, 48], [25, 26, 46]]⟩,
  ⟨[(2, 8), (6, 9)], 2, [3], [[3, 4, 8]]⟩,
  ⟨[(6, 8)], 1, [49, 50], [[48, 49, 50]]⟩,
  ⟨[(2, 8)], 2, [20, 22], [[21, 22, 50], [20, 21, 26]]⟩,
  ⟨[(3, 8), (4, 9)], 2, [23, 27], [[23, 24, 28], [27, 28, 32]]⟩,
  ⟨[(2, 9)], 1, [16, 17], [[16, 17, 49]]⟩,
  ⟨[(4, 9)], 2, [15, 18], [[15, 17, 19], [18, 19, 22]]⟩,
  ⟨[(4, 9), (5, 10)], 2, [12, 14], [[13, 14, 47], [12, 13, 16]]⟩,
  ⟨[(7, 9)], 2, [6, 10], [[6, 9, 11], [10, 11, 14]]⟩,
  ⟨[(0, 1), (1, 6), (2, 9), (3, 10), (4, 7), (5, 7), (6, 7), (7, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 17, 2291438665, 18125897, 34903113, 9289, 521, 4, 2397257, 136265],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [28], [], [], [12], [], [], [0], [], [], [0, 1], [], [3], [], [], [4], [], [], [4, 5], [], [], [], [10], [], [7], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21], [], [7, 8], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [12, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 23], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 13, 14, 16, 17, 19], [0, 1, 2, 16, 17], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [25, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28], [15], [3, 4, 5, 6, 9, 10, 11, 13, 14], [10, 14], [0, 1, 2], [3, 4, 5, 6, 9, 11], [3, 6], [4, 5, 9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5467


open D5467
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5467
namespace Bench.D5493
namespace D5493
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 13), (0, 19), (0, 21), (1, 2), (1, 21), (2, 3), (2, 20), (2, 21), (3, 4), (3, 16), (3, 17), (3, 20), (4, 5), (4, 17), (4, 18), (5, 6), (5, 18), (6, 7), (6, 12), (6, 18), (7, 8), (7, 12), (7, 15), (8, 9), (8, 15), (9, 10), (9, 14), (9, 15), (10, 11), (10, 13), (10, 14), (11, 13), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 16), (13, 19), (14, 15), (16, 17), (16, 19), (16, 20), (17, 18), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 3, 42], [[2, 3, 42]]⟩,
  ⟨[], 1, [41, 45], [[41, 42, 45]]⟩,
  ⟨[], 1, [46, 48], [[45, 46, 48]]⟩,
  ⟨[(1, 3)], 2, [4, 50], [[3, 4, 49], [48, 49, 50]]⟩,
  ⟨[(1, 4)], 1, [11, 13], [[11, 13, 46]]⟩,
  ⟨[(1, 4)], 2, [7, 9], [[7, 8, 13], [8, 9, 50]]⟩,
  ⟨[(0, 5)], 1, [33], [[1, 2, 33]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 33]]⟩,
  ⟨[], 1, [32, 40], [[31, 32, 40]]⟩,
  ⟨[(2, 6)], 2, [35, 37], [[34, 37, 41], [34, 35, 40]]⟩,
  ⟨[(1, 6)], 2, [12, 38], [[37, 38, 44], [11, 12, 44]]⟩,
  ⟨[], 1, [39, 47], [[38, 39, 47]]⟩,
  ⟨[(6, 7)], 2, [10, 16], [[10, 12, 15], [15, 16, 47]]⟩,
  ⟨[], 1, [14, 18], [[14, 16, 18]]⟩,
  ⟨[(6, 8)], 2, [17, 20], [[17, 18, 21], [20, 21, 39]]⟩,
  ⟨[(2, 9)], 1, [27, 28], [[27, 28, 32]]⟩,
  ⟨[(1, 9)], 2, [29, 36], [[28, 29, 43], [35, 36, 43]]⟩,
  ⟨[(0, 9), (3, 10)], 2, [0, 5], [[0, 4, 6], [5, 6, 9]]⟩,
  ⟨[(2, 9), (3, 10)], 2, [19, 24], [[23, 24, 36], [19, 20, 23]]⟩,
  ⟨[(0, 9)], 2, [22, 25], [[22, 24, 26], [25, 26, 29]]⟩,
  ⟨[(0, 2), (1, 3), (2, 4), (3, 7), (4, 6), (5, 8), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1197217, 4, 306857121, 17450145, 2209, 4257, 66721, 8, 289, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [4], [], [], [4, 5], [], [], [], [22], [], [12], [], [], [11], [], [], [9, 11], [], [3], [], [], [0], [], [], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29], [4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 6, 7], [2, 3], [9, 10, 11, 12, 13, 14, 15, 16], [9, 10, 11, 12, 13, 14], [9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27, 28, 29], [4, 5, 22, 23, 24, 25, 26, 27, 28, 29], [29], [0, 1, 6], [16], [4, 5, 22, 23, 24, 25, 26, 27], [22, 24], [12, 13], [4, 5, 23, 25, 26], [25], [4, 5, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5493


open D5493
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5493
namespace Bench.D5529
namespace D5529
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 17), (1, 2), (1, 12), (2, 3), (2, 12), (2, 13), (3, 4), (3, 13), (4, 5), (4, 13), (4, 14), (5, 6), (5, 14), (5, 18), (6, 7), (6, 18), (6, 19), (7, 8), (7, 16), (7, 19), (8, 9), (8, 16), (8, 20), (9, 10), (9, 20), (10, 11), (10, 17), (10, 20), (11, 17), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (14, 15), (14, 18), (15, 16), (15, 18), (15, 19), (16, 17), (16, 19), (16, 20), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [15, 16, 39], [[15, 16, 39]]⟩,
  ⟨[(1, 2)], 1, [14, 18], [[14, 16, 18]]⟩,
  ⟨[(1, 3)], 1, [38, 41], [[38, 39, 41]]⟩,
  ⟨[(1, 3)], 2, [19, 42], [[41, 42, 47], [18, 19, 47]]⟩,
  ⟨[(3, 4)], 1, [17, 22], [[17, 19, 22]]⟩,
  ⟨[(3, 4)], 2, [21, 40], [[21, 22, 44], [40, 42, 44]]⟩,
  ⟨[(0, 5)], 1, [11, 13], [[11, 13, 15]]⟩,
  ⟨[], 1, [12, 37], [[12, 13, 37]]⟩,
  ⟨[(1, 6)], 2, [32, 34], [[32, 33, 37], [33, 34, 38]]⟩,
  ⟨[(0, 6)], 2, [35], [[34, 35, 40]]⟩,
  ⟨[(4, 6)], 1, [20, 24], [[20, 21, 24]]⟩,
  ⟨[], 1, [25, 45], [[24, 25, 45]]⟩,
  ⟨[(4, 7)], 2, [36, 46], [[43, 45, 46], [35, 36, 43]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 46]]⟩,
  ⟨[(8, 9)], 1, [28, 31], [[28, 29, 31]]⟩,
  ⟨[], 1, [3], [[1, 3, 31]]⟩,
  ⟨[(7, 9)], 2, [2], [[2, 3, 36]]⟩,
  ⟨[(4, 9)], 2, [23, 26], [[23, 25, 27], [26, 27, 30]]⟩,
  ⟨[(1, 9)], 1, [9, 10], [[9, 10, 12]]⟩,
  ⟨[(0, 9)], 2, [6, 7], [[6, 8, 10], [7, 8, 32]]⟩,
  ⟨[(4, 9)], 2, [0, 4], [[0, 2, 5], [4, 5, 7]]⟩,
  ⟨[(0, 9), (1, 10), (2, 4), (3, 9), (4, 5), (6, 9), (7, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 273, 8785, 17179869188, 2247249, 8, 68177, 543313, 34753105],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [0], [], [0, 1], [], [], [2], [], [2, 4], [], [], [19], [], [], [26], [], [], [], [22], [], [14], [], [], [5], [], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 3], [0, 1, 2, 3, 4, 16, 18], [], [0, 1, 2, 3, 4, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [7], [2, 4, 18], [0, 1, 2, 3, 4, 16, 17, 18], [19, 27], [0, 1, 2, 3, 4, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 16, 17, 18, 19, 25, 27], [0, 1, 2, 3, 4, 16, 17, 18, 19, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 7, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [20, 22], [13, 14], [0, 1, 2, 3, 4, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [24, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5529


open D5529
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5529
namespace Bench.D5531
namespace D5531
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 12), (1, 17), (2, 3), (2, 12), (3, 4), (3, 12), (3, 13), (4, 5), (4, 13), (4, 18), (5, 6), (5, 18), (5, 19), (6, 7), (6, 19), (7, 8), (7, 15), (7, 19), (8, 9), (8, 15), (8, 20), (9, 10), (9, 20), (10, 11), (10, 16), (10, 20), (11, 16), (11, 17), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 18), (14, 15), (14, 18), (14, 19), (15, 16), (15, 19), (15, 20), (16, 17), (16, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 39], [[33, 34, 39]]⟩,
  ⟨[], 1, [41, 43], [[39, 41, 43]]⟩,
  ⟨[(2, 3)], 1, [40, 47], [[40, 41, 47]]⟩,
  ⟨[(0, 4)], 2, [32, 38], [[37, 38, 40], [32, 33, 37]]⟩,
  ⟨[(3, 4)], 1, [9, 10], [[9, 10, 32]]⟩,
  ⟨[(3, 4)], 2, [8, 13], [[8, 10, 12], [12, 13, 38]]⟩,
  ⟨[(0, 4)], 2, [11, 16], [[11, 13, 15], [15, 16, 47]]⟩,
  ⟨[(3, 5)], 1, [6, 7], [[6, 7, 9]]⟩,
  ⟨[(1, 6)], 1, [35, 42], [[34, 35, 42]]⟩,
  ⟨[(6, 7)], 1, [36, 45], [[35, 36, 45]]⟩,
  ⟨[(1, 8)], 2, [3, 5], [[4, 5, 36], [3, 4, 7]]⟩,
  ⟨[(1, 8)], 1, [30, 31], [[30, 31, 45]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(1, 8)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(1, 8)], 1, [27, 28], [[27, 28, 30]]⟩,
  ⟨[(6, 8)], 2, [29, 44], [[28, 29, 46], [42, 44, 46]]⟩,
  ⟨[(2, 9)], 1, [20, 21], [[20, 21, 43]]⟩,
  ⟨[(2, 10)], 2, [19, 24], [[23, 24, 44], [19, 20, 23]]⟩,
  ⟨[(2, 9), (3, 10)], 2, [14, 17], [[14, 16, 18], [17, 18, 21]]⟩,
  ⟨[(3, 9), (8, 10)], 2, [22, 25], [[25, 26, 29], [22, 24, 26]]⟩,
  ⟨[(0, 1), (1, 7), (2, 5), (3, 7), (5, 7), (6, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 1097, 8589934609, 1198409, 306858313, 4, 8521, 67913, 17451337],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [10], [], [14], [], [14, 17], [], [], [20], [], [], [18], [], [], [2], [], [], [2, 3], [], [5], [], [], [1], [], [], [0, 1], [9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [14, 17, 22], [], [2, 3, 6, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [10, 13], [14, 17, 22, 24], [20, 21], [2, 3, 6, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [14, 17, 20, 21, 22, 23, 24], [14, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 4, 5, 7, 8], [2, 3, 6], [4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 7], [18, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5531


open D5531
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5531
namespace Bench.D5532
namespace D5532
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 14), (1, 2), (1, 12), (1, 14), (2, 3), (2, 12), (3, 4), (3, 12), (3, 15), (4, 5), (4, 15), (5, 6), (5, 15), (5, 16), (6, 7), (6, 16), (6, 19), (7, 8), (7, 19), (8, 9), (8, 17), (8, 19), (9, 10), (9, 17), (9, 20), (10, 11), (10, 18), (10, 20), (11, 14), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 17), (13, 18), (13, 20), (14, 18), (15, 16), (16, 17), (16, 19), (17, 19), (17, 20), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [30, 31, 41], [[30, 31, 41]]⟩,
  ⟨[], 1, [37, 39], [[37, 39, 41]]⟩,
  ⟨[(1, 3)], 1, [27, 28], [[27, 28, 31]]⟩,
  ⟨[(1, 3)], 2, [29, 40], [[39, 40, 47], [28, 29, 47]]⟩,
  ⟨[(2, 4)], 1, [32, 33], [[32, 33, 37]]⟩,
  ⟨[(2, 5)], 2, [36, 46], [[32, 36, 38], [38, 40, 46]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 46]]⟩,
  ⟨[(5, 6)], 1, [21, 22], [[21, 22, 25]]⟩,
  ⟨[], 1, [23, 45], [[22, 23, 45]]⟩,
  ⟨[(4, 7)], 2, [35, 44], [[35, 36, 43], [43, 44, 45]]⟩,
  ⟨[(3, 7), (5, 8)], 2, [24], [[24, 26, 29]]⟩,
  ⟨[(3, 7)], 1, [34, 42], [[34, 35, 42]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 42]]⟩,
  ⟨[(5, 8)], 2, [13, 18], [[17, 18, 44], [13, 15, 17]]⟩,
  ⟨[(4, 8)], 2, [16, 19], [[19, 20, 23], [16, 18, 20]]⟩,
  ⟨[(0, 9)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(2, 8)], 2, [0, 4], [[0, 2, 5], [4, 5, 33]]⟩,
  ⟨[(5, 9)], 1, [11, 12], [[11, 12, 14]]⟩,
  ⟨[(7, 9)], 2, [8, 9], [[8, 10, 12], [9, 10, 34]]⟩,
  ⟨[(5, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 8), (1, 9), (2, 10), (3, 5), (4, 7), (5, 7), (6, 10), (7, 8), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 4294967313, 4, 1097, 35145, 4794697, 287910217, 272713, 69806409],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [5], [], [0], [], [0, 1], [], [], [2], [], [2, 4], [], [], [11], [], [], [9], [], [], [8, 9], [], [18], [], [], [], [14], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [25], [], [5, 6], [0, 1, 3], [0, 1, 2, 3, 4, 12, 13], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 15, 16, 17], [5, 6, 22], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 15, 16, 17, 20], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26], [2, 4, 12], [8, 9, 10, 11, 16, 17], [10, 11], [8, 9, 17], [18, 19], [14, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5532


open D5532
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5532
namespace Bench.D7046
namespace D7046
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 19), (0, 21), (1, 2), (1, 15), (1, 19), (2, 3), (2, 13), (2, 15), (3, 4), (3, 13), (4, 5), (4, 13), (4, 18), (5, 6), (5, 18), (6, 7), (6, 17), (6, 18), (7, 8), (7, 17), (7, 20), (8, 9), (8, 12), (8, 20), (9, 10), (9, 12), (10, 11), (10, 12), (10, 21), (11, 21), (12, 13), (12, 14), (12, 16), (12, 20), (12, 21), (13, 14), (13, 15), (13, 16), (13, 18), (14, 15), (14, 19), (14, 21), (15, 19), (16, 17), (16, 18), (16, 20), (17, 18), (17, 20), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [41, 42, 44], [[41, 42, 44]]⟩,
  ⟨[(0, 2)], 1, [37, 38], [[37, 38, 41]]⟩,
  ⟨[(2, 3)], 1, [32, 33], [[32, 33, 37]]⟩,
  ⟨[(1, 3)], 2, [36, 50], [[33, 36, 43], [42, 43, 50]]⟩,
  ⟨[(0, 4)], 1, [5, 6], [[5, 6, 44]]⟩,
  ⟨[(0, 4)], 2, [0, 3], [[2, 3, 50], [0, 2, 6]]⟩,
  ⟨[], 1, [31], [[1, 3, 31]]⟩,
  ⟨[(3, 4)], 2, [28, 29], [[28, 30, 31], [29, 30, 36]]⟩,
  ⟨[(0, 4), (2, 5)], 2, [4, 8], [[4, 5, 9], [8, 9, 38]]⟩,
  ⟨[(1, 5)], 1, [34, 39], [[32, 34, 39]]⟩,
  ⟨[], 1, [40, 46], [[39, 40, 46]]⟩,
  ⟨[], 1, [45, 48], [[45, 46, 48]]⟩,
  ⟨[(5, 8)], 2, [35, 49], [[34, 35, 47], [45, 47, 49]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 49]]⟩,
  ⟨[(7, 8)], 2, [20, 24], [[20, 22, 25], [24, 25, 35]]⟩,
  ⟨[(2, 8)], 2, [23, 26], [[23, 24, 27], [26, 27, 29]]⟩,
  ⟨[(5, 8), (7, 9)], 2, [17, 19], [[18, 19, 48], [17, 18, 21]]⟩,
  ⟨[(6, 9)], 1, [13, 14], [[13, 14, 40]]⟩,
  ⟨[(6, 9)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(1, 9), (6, 10)], 2, [7, 10], [[7, 8, 11], [10, 11, 13]]⟩,
  ⟨[(0, 3), (1, 4), (2, 9), (3, 10), (5, 6), (6, 8), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17994897, 273, 8607929489, 33, 17197864081, 300177, 17553, 4, 4363409, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [23], [], [], [17], [], [0], [], [0, 1], [], [], [2], [], [], [2, 3], [], [6], [], [], [], [9], [], [7], [], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16], [], [], [9, 10], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 27], [17, 18], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 27, 28], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 23, 24, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 26, 27, 28, 29], [23, 24], [6, 9, 10, 11, 12, 13], [2, 3, 5, 6, 9, 10, 11, 12, 13, 14], [9, 10, 12], [2, 3, 5], [6, 11], [22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7046


open D7046
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7046
namespace Bench.D7240
namespace D7240
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (0, 13), (0, 16), (1, 2), (1, 16), (2, 3), (2, 16), (2, 17), (3, 4), (3, 17), (3, 20), (3, 21), (4, 5), (4, 20), (5, 6), (5, 18), (5, 20), (6, 7), (6, 18), (6, 19), (7, 8), (7, 19), (8, 9), (8, 12), (8, 14), (8, 19), (9, 10), (9, 14), (9, 15), (10, 11), (10, 15), (11, 13), (11, 15), (12, 13), (12, 14), (12, 16), (12, 17), (12, 18), (12, 19), (12, 21), (13, 14), (13, 15), (14, 15), (16, 17), (17, 21), (18, 19), (18, 20), (18, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [11, 13, 46], [[11, 13, 46]]⟩,
  ⟨[(0, 2)], 1, [7, 9], [[7, 9, 11]]⟩,
  ⟨[(0, 3)], 1, [38, 41], [[38, 41, 46]]⟩,
  ⟨[(0, 4)], 2, [8, 37], [[37, 38, 45], [8, 9, 45]]⟩,
  ⟨[], 0, [3, 33], [[1, 3, 33]]⟩,
  ⟨[], 1, [34, 43], [[33, 34, 43]]⟩,
  ⟨[(5, 7)], 1, [2, 35], [[2, 3, 35]]⟩,
  ⟨[(5, 7)], 2, [36, 44], [[35, 36, 42], [42, 43, 44]]⟩,
  ⟨[(4, 7), (5, 8)], 2, [4], [[2, 4, 37]]⟩,
  ⟨[(3, 6)], 2, [0, 5], [[5, 6, 8], [0, 4, 6]]⟩,
  ⟨[(4, 7)], 1, [25, 26], [[25, 26, 36]]⟩,
  ⟨[(5, 7)], 2, [24, 30], [[24, 26, 29], [29, 30, 44]]⟩,
  ⟨[(1, 8)], 1, [12, 50], [[12, 13, 50]]⟩,
  ⟨[(0, 8)], 2, [39, 48], [[48, 49, 50], [39, 41, 49]]⟩,
  ⟨[(5, 9)], 2, [27, 47], [[25, 27, 40], [39, 40, 47]]⟩,
  ⟨[(1, 8), (3, 9)], 2, [28, 31], [[31, 32, 34], [28, 30, 32]]⟩,
  ⟨[(3, 9)], 1, [20, 21], [[20, 21, 47]]⟩,
  ⟨[(5, 10)], 2, [16, 18], [[16, 17, 20], [17, 18, 48]]⟩,
  ⟨[(0, 9)], 2, [10, 14], [[14, 15, 18], [10, 12, 15]]⟩,
  ⟨[(1, 9), (5, 10)], 2, [19, 22], [[22, 23, 27], [19, 21, 23]]⟩,
  ⟨[(0, 6), (1, 4), (3, 4), (4, 5), (5, 6), (6, 9), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 71910561, 1095320737, 16, 545, 148641, 2180257, 4257, 8353],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [18], [], [17, 18], [], [], [28], [], [], [], [3], [], [], [2, 3], [], [4], [], [], [1], [], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 17, 18, 19, 25, 26, 27, 28, 29], [], [0, 1], [], [14], [], [], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29], [7, 8], [22], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 16, 17, 18, 19, 25, 26, 27, 28, 29], [19], [17, 18, 19, 25, 26], [2, 3, 5, 11, 12, 13, 17, 18, 19, 25, 26, 27, 28, 29], [2, 3, 4, 5, 6, 10, 11, 12, 13, 17, 18, 19, 25, 26, 27, 28, 29], [17, 18, 19, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 22, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29], [14, 15], [17, 18, 26], [28, 29], [4, 6], [2, 3, 5], [2, 3, 5, 11, 13], [13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7240


open D7240
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7240
noncomputable def D5466seed1_0 := weave 18 Bench.D5466.init Bench.D5467.init
noncomputable def D5466seed1_1 := weave 18 Bench.D5493.init Bench.D5529.init
noncomputable def D5466seed1_2 := weave 18 Bench.D5531.init Bench.D5532.init
noncomputable def D5466seed1_3 := weave 18 Bench.D7046.init Bench.D7240.init
noncomputable def D5466seed2_0 := weave 19 D5466seed1_0 D5466seed1_1
noncomputable def D5466seed2_1 := weave 19 D5466seed1_2 D5466seed1_3
noncomputable def D5466seed3_0 := weave 20 D5466seed2_0 D5466seed2_1
theorem D5466v0 : Verified Wide12x3.dims Wide12x3.wires D5466seed3_0 0 D5466seed3_0 := start _ _ _
theorem D5466ck9 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 9 D5466seed3_0 = true := by decide +kernel
theorem D5466v9 : Verified Wide12x3.dims Wide12x3.wires D5466seed3_0 9 (validMask Wide12x3.dims) := chunk_verified (n:=9) Wide12x3.good Wide12x3.perm D5466v0 D5466ck9
theorem D5466split3_0 : Full Wide12x2.dims Wide12x2.wires D5466seed2_0 9 ∧ Full Wide12x2.dims Wide12x2.wires D5466seed2_1 9 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D5466v9
theorem D5466split2_0 : Full Wide12x1.dims Wide12x1.wires D5466seed1_0 9 ∧ Full Wide12x1.dims Wide12x1.wires D5466seed1_1 9 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D5466split3_0.1
theorem D5466split2_1 : Full Wide12x1.dims Wide12x1.wires D5466seed1_2 9 ∧ Full Wide12x1.dims Wide12x1.wires D5466seed1_3 9 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D5466split3_0.2
theorem D5466split1_0 : Full gs net Bench.D5466.init 9 ∧ Full gs net Bench.D5467.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5466split2_0.1
theorem D5466split1_1 : Full gs net Bench.D5493.init 9 ∧ Full gs net Bench.D5529.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5466split2_0.2
theorem D5466split1_2 : Full gs net Bench.D5531.init 9 ∧ Full gs net Bench.D5532.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5466split2_1.1
theorem D5466split1_3 : Full gs net Bench.D7046.init 9 ∧ Full gs net Bench.D7240.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5466split2_1.2
theorem Bench.D5466.result : Certified Bench.D5466.D5466.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5466.program_ok routing D5466split1_0.1
#print axioms Bench.D5466.result
theorem Bench.D5467.result : Certified Bench.D5467.D5467.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5467.program_ok routing D5466split1_0.2
#print axioms Bench.D5467.result
theorem Bench.D5493.result : Certified Bench.D5493.D5493.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5493.program_ok routing D5466split1_1.1
#print axioms Bench.D5493.result
theorem Bench.D5529.result : Certified Bench.D5529.D5529.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5529.program_ok routing D5466split1_1.2
#print axioms Bench.D5529.result
theorem Bench.D5531.result : Certified Bench.D5531.D5531.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5531.program_ok routing D5466split1_2.1
#print axioms Bench.D5531.result
theorem Bench.D5532.result : Certified Bench.D5532.D5532.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5532.program_ok routing D5466split1_2.2
#print axioms Bench.D5532.result
theorem Bench.D7046.result : Certified Bench.D7046.D7046.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7046.program_ok routing D5466split1_3.1
#print axioms Bench.D7046.result
theorem Bench.D7240.result : Certified Bench.D7240.D7240.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7240.program_ok routing D5466split1_3.2
#print axioms Bench.D7240.result
