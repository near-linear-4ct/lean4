import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D1679
namespace D1679
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 18), (1, 21), (2, 3), (2, 18), (2, 20), (3, 4), (3, 19), (3, 20), (4, 5), (4, 17), (4, 19), (5, 6), (5, 17), (6, 7), (6, 12), (6, 15), (6, 17), (7, 8), (7, 15), (8, 9), (8, 13), (8, 15), (9, 10), (9, 13), (10, 11), (10, 13), (10, 14), (11, 12), (11, 14), (11, 21), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 21), (13, 14), (13, 15), (14, 15), (16, 17), (16, 18), (16, 19), (16, 20), (17, 19), (18, 20), (18, 21), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 38, 44], [[36, 38, 44]]⟩,
  ⟨[], 1, [46, 48], [[44, 46, 48]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 48]]⟩,
  ⟨[(1, 4)], 1, [39, 49], [[38, 39, 49]]⟩,
  ⟨[(3, 4)], 2, [3, 5], [[3, 4, 7], [4, 5, 49]]⟩,
  ⟨[(3, 5)], 1, [31, 33], [[31, 33, 39]]⟩,
  ⟨[], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(3, 5)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 5)], 1, [45, 50], [[45, 46, 50]]⟩,
  ⟨[(0, 6)], 2, [37, 47], [[43, 45, 47], [36, 37, 43]]⟩,
  ⟨[(3, 6)], 1, [32, 34], [[31, 32, 34]]⟩,
  ⟨[(5, 7)], 1, [18, 20], [[18, 20, 37]]⟩,
  ⟨[(5, 8)], 2, [19, 42], [[34, 35, 42], [18, 19, 35]]⟩,
  ⟨[(3, 8)], 1, [13, 14], [[13, 14, 47]]⟩,
  ⟨[(0, 8)], 2, [9, 11], [[9, 10, 14], [10, 11, 50]]⟩,
  ⟨[(1, 8)], 2, [6], [[6, 8, 11]]⟩,
  ⟨[(0, 7), (5, 8)], 2, [12, 15], [[15, 16, 20], [12, 13, 16]]⟩,
  ⟨[(3, 8)], 1, [40, 41], [[40, 41, 42]]⟩,
  ⟨[(6, 9)], 2, [28, 29], [[29, 30, 40], [28, 30, 32]]⟩,
  ⟨[(6, 9)], 1, [24, 25], [[24, 25, 41]]⟩,
  ⟨[(0, 9)], 2, [17, 21], [[17, 19, 22], [21, 22, 25]]⟩,
  ⟨[(0, 9), (6, 10)], 2, [23, 26], [[26, 27, 29], [23, 24, 27]]⟩,
  ⟨[(0, 2), (1, 4), (2, 5), (3, 4), (4, 7), (5, 7), (6, 7), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[299593, 19042889, 1151504969, 561737, 68719776329, 8777, 17, 1097, 265, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [21], [], [24], [], [], [], [10], [], [], [11], [], [9], [], [], [], [8, 9], [], [2], [], [], [2, 3], [], [1], [], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 7, 14, 15, 17], [6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 7, 14, 15], [15], [], [8, 9, 16], [8, 9, 10, 11, 12, 13, 16, 18, 19, 20, 24, 27, 28, 29], [8, 9, 10, 11, 12, 13, 16, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29], [0, 1, 5], [2, 3, 4], [0, 1, 2, 3, 4, 5, 7], [8, 9, 16, 19], [8, 9, 10, 11, 12, 13, 16, 18, 19, 20, 24, 27, 28], [8, 9, 11, 13, 16, 18, 19], [8, 9, 10, 11, 12, 13, 16, 18, 19, 20], [11, 13], [24, 27], [21, 25], [10, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1679


open D1679
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1679
namespace Bench.D1680
namespace D1680
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 19), (1, 20), (2, 3), (2, 20), (3, 4), (3, 14), (3, 20), (4, 5), (4, 13), (4, 14), (4, 16), (5, 6), (5, 15), (5, 16), (6, 7), (6, 12), (6, 15), (7, 8), (7, 12), (8, 9), (8, 12), (8, 18), (9, 10), (9, 18), (9, 21), (10, 11), (10, 21), (11, 13), (11, 19), (11, 21), (12, 15), (12, 17), (12, 18), (13, 14), (13, 16), (13, 17), (13, 18), (13, 19), (13, 21), (14, 19), (14, 20), (15, 16), (15, 17), (16, 17), (17, 18), (18, 21), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [39, 40, 48], [[39, 40, 48]]⟩,
  ⟨[(0, 2)], 1, [38, 47], [[38, 39, 47]]⟩,
  ⟨[], 1, [45, 46], [[45, 46, 47]]⟩,
  ⟨[(0, 3)], 2, [34, 36], [[34, 35, 46], [35, 36, 48]]⟩,
  ⟨[(2, 4)], 1, [12, 14], [[12, 14, 38]]⟩,
  ⟨[(0, 4)], 2, [11, 16], [[16, 17, 45], [11, 14, 17]]⟩,
  ⟨[(3, 4)], 2, [15, 19], [[15, 16, 20], [19, 20, 34]]⟩,
  ⟨[], 1, [18, 22], [[18, 19, 22]]⟩,
  ⟨[(2, 5)], 2, [21, 25], [[21, 22, 24], [24, 25, 36]]⟩,
  ⟨[], 1, [23, 27], [[23, 25, 27]]⟩,
  ⟨[(1, 6)], 2, [28, 42], [[27, 28, 49], [40, 42, 49]]⟩,
  ⟨[(0, 7)], 1, [13, 37], [[12, 13, 37]]⟩,
  ⟨[], 1, [41, 43], [[37, 41, 43]]⟩,
  ⟨[(0, 9)], 2, [32, 33], [[31, 32, 41], [31, 33, 42]]⟩,
  ⟨[(7, 9)], 1, [8, 9], [[8, 9, 13]]⟩,
  ⟨[(0, 9)], 2, [10, 50], [[43, 44, 50], [9, 10, 44]]⟩,
  ⟨[(6, 9), (7, 10)], 2, [26, 29], [[29, 30, 33], [26, 28, 30]]⟩,
  ⟨[(8, 10)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(7, 9)], 2, [0, 5], [[0, 2, 4], [4, 5, 50]]⟩,
  ⟨[(6, 9)], 2, [3, 6], [[3, 5, 7], [6, 7, 10]]⟩,
  ⟨[(0, 6), (1, 9), (2, 10), (3, 6), (4, 6), (5, 6), (6, 10), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[559433, 4425, 585, 67913, 16713, 34360297801, 35948873, 4, 33, 279218505],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [2], [], [], [0], [], [], [0, 1], [], [], [9], [], [], [], [23], [], [], [20], [], [19], [], [17, 19], [], [], [16], [], [], [6], [5, 6, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [5, 6], [20, 21], [], [17, 18, 19], [9, 13], [24], [20, 21, 22, 23, 24, 25, 27, 28], [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 7, 8, 9, 12, 13], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 7, 8], [0, 1, 8], [22, 23], [20, 21, 25], [20, 21, 22, 23, 25, 27], [17, 18, 19, 26], [14, 16], [2, 3]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1680


open D1680
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1680
namespace Bench.D1682
namespace D1682
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 19), (1, 21), (2, 3), (2, 20), (2, 21), (3, 4), (3, 16), (3, 20), (4, 5), (4, 16), (4, 17), (5, 6), (5, 17), (6, 7), (6, 12), (6, 15), (6, 17), (7, 8), (7, 15), (8, 9), (8, 13), (8, 15), (9, 10), (9, 13), (10, 11), (10, 13), (10, 14), (11, 12), (11, 14), (11, 19), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (13, 15), (14, 15), (16, 17), (16, 18), (16, 20), (18, 19), (18, 20), (18, 21), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 37, 43], [[36, 37, 43]]⟩,
  ⟨[(0, 2)], 1, [38, 44], [[36, 38, 44]]⟩,
  ⟨[(0, 3)], 1, [13, 14], [[13, 14, 43]]⟩,
  ⟨[(0, 4)], 1, [45, 47], [[44, 45, 47]]⟩,
  ⟨[(3, 5)], 2, [9, 11], [[10, 11, 45], [9, 10, 13]]⟩,
  ⟨[(2, 5)], 1, [39, 46], [[38, 39, 46]]⟩,
  ⟨[(5, 6)], 1, [31, 33], [[31, 33, 39]]⟩,
  ⟨[], 1, [2], [[1, 2, 33]]⟩,
  ⟨[], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(5, 7)], 2, [5, 48], [[46, 48, 49], [4, 5, 49]]⟩,
  ⟨[(3, 7)], 2, [50], [[47, 48, 50]]⟩,
  ⟨[(2, 6)], 2, [6, 8], [[6, 7, 11], [7, 8, 50]]⟩,
  ⟨[(3, 6)], 2, [3], [[3, 5, 8]]⟩,
  ⟨[(2, 6)], 1, [32, 34], [[31, 32, 34]]⟩,
  ⟨[], 1, [35, 42], [[34, 35, 42]]⟩,
  ⟨[(1, 8)], 2, [19, 20], [[18, 19, 35], [18, 20, 37]]⟩,
  ⟨[(0, 7)], 2, [12, 15], [[12, 14, 16], [15, 16, 20]]⟩,
  ⟨[(1, 8)], 1, [40, 41], [[40, 41, 42]]⟩,
  ⟨[(6, 9)], 2, [28, 29], [[29, 30, 40], [28, 30, 32]]⟩,
  ⟨[(0, 9)], 1, [17, 22], [[17, 19, 22]]⟩,
  ⟨[(6, 9)], 2, [21, 24], [[21, 22, 25], [24, 25, 41]]⟩,
  ⟨[(0, 9)], 2, [23, 26], [[26, 27, 29], [23, 24, 27]]⟩,
  ⟨[(0, 5), (1, 2), (2, 3), (3, 4), (4, 7), (5, 7), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[299593, 19042889, 1151504969, 561737, 1097, 16969, 274878206537, 4, 137, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [20], [], [], [], [14], [], [], [15], [], [25], [], [], [8], [], [], [], [8, 9], [], [4], [], [], [2, 4], [], [1], [], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13], [6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 7, 10, 12], [10], [8, 9, 11, 25, 27, 29], [8, 9, 11], [], [8, 9, 11, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29], [0, 1, 5], [2, 3, 4], [0, 1, 2, 3, 4, 5, 7], [25, 27], [8, 9, 11, 25, 27, 28, 29], [15, 24], [8, 9, 11, 14, 15, 16, 17, 18, 19, 20, 24, 25, 26, 27, 28, 29], [8, 9, 11, 15, 24, 25, 26, 27, 28, 29], [8, 9, 11, 14, 15, 16, 17, 24, 25, 26, 27, 28, 29], [19, 20], [14, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1682


open D1682
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1682
namespace Bench.D1705
namespace D1705
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 18), (3, 4), (3, 18), (3, 19), (4, 5), (4, 19), (5, 6), (5, 13), (5, 14), (5, 19), (6, 7), (6, 14), (6, 15), (7, 8), (7, 15), (8, 9), (8, 15), (8, 16), (9, 10), (9, 16), (10, 11), (10, 16), (10, 17), (11, 17), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 17), (13, 19), (14, 15), (15, 16), (16, 17), (17, 18), (17, 19), (17, 20), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [18, 19, 40], [[18, 19, 40]]⟩,
  ⟨[(0, 2)], 1, [13, 15], [[13, 15, 18]]⟩,
  ⟨[], 1, [14, 37], [[14, 15, 37]]⟩,
  ⟨[(0, 3)], 2, [32, 34], [[33, 34, 40], [32, 33, 37]]⟩,
  ⟨[(3, 4)], 1, [36, 38], [[32, 36, 38]]⟩,
  ⟨[(3, 5)], 2, [41, 42], [[35, 36, 42], [34, 35, 41]]⟩,
  ⟨[], 1, [28, 29], [[28, 29, 42]]⟩,
  ⟨[], 1, [27, 30], [[27, 29, 30]]⟩,
  ⟨[(3, 7)], 1, [39, 44], [[38, 39, 44]]⟩,
  ⟨[(3, 8)], 1, [31, 45], [[30, 31, 45]]⟩,
  ⟨[(3, 8)], 2, [46, 47], [[43, 44, 46], [43, 45, 47]]⟩,
  ⟨[(0, 8), (7, 9)], 2, [16], [[14, 16, 39]]⟩,
  ⟨[], 1, [11, 12], [[11, 12, 16]]⟩,
  ⟨[(0, 8)], 2, [8, 9], [[8, 10, 12], [9, 10, 46]]⟩,
  ⟨[(3, 9)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(7, 8)], 2, [0, 4], [[4, 5, 47], [0, 2, 5]]⟩,
  ⟨[(3, 8)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(4, 9)], 1, [23, 24], [[23, 24, 41]]⟩,
  ⟨[(5, 9)], 2, [22, 25], [[22, 24, 26], [25, 26, 28]]⟩,
  ⟨[(1, 9), (5, 10)], 2, [17, 20], [[20, 21, 23], [17, 19, 21]]⟩,
  ⟨[(0, 3), (1, 8), (2, 4), (3, 7), (4, 7), (5, 7), (6, 9), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4294986057, 18761, 35145, 534857, 17967433, 575809865, 17, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [8], [], [5], [], [5, 6], [], [], [10], [], [], [], [10, 12], [], [26], [], [], [1], [], [0, 1], [], [], [2], [], [2, 3], [], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [24, 25], [23, 24, 25, 26, 27], [0, 1, 4, 21, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 19, 20, 21, 23, 24, 25, 26, 27], [25], [0, 1, 2, 3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27], [10, 12, 13], [26, 27], [0, 1, 4], [2, 3, 19], [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 10, 12, 13, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6, 11], [7, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1705


open D1705
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1705
namespace Bench.D1706
namespace D1706
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 18), (3, 4), (3, 18), (3, 19), (4, 5), (4, 19), (5, 6), (5, 12), (5, 19), (6, 7), (6, 12), (6, 15), (7, 8), (7, 13), (7, 15), (8, 9), (8, 13), (8, 17), (9, 10), (9, 17), (10, 11), (10, 16), (10, 17), (11, 16), (11, 20), (12, 14), (12, 15), (12, 16), (12, 19), (13, 14), (13, 15), (13, 17), (14, 15), (14, 16), (14, 17), (16, 17), (16, 18), (16, 19), (16, 20), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 38, 41], [[36, 38, 41]]⟩,
  ⟨[(0, 2)], 1, [37, 39], [[36, 37, 39]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 39]]⟩,
  ⟨[(0, 4)], 2, [34, 42], [[32, 34, 40], [40, 41, 42]]⟩,
  ⟨[(0, 4)], 1, [17, 18], [[17, 18, 33]]⟩,
  ⟨[(4, 5)], 1, [13, 14], [[13, 14, 17]]⟩,
  ⟨[(3, 5)], 2, [15, 44], [[34, 35, 44], [14, 15, 35]]⟩,
  ⟨[], 1, [43, 46], [[43, 44, 46]]⟩,
  ⟨[(6, 7)], 1, [45, 47], [[43, 45, 47]]⟩,
  ⟨[(7, 8)], 1, [30, 31], [[30, 31, 45]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(7, 8)], 2, [0, 4], [[4, 5, 47], [0, 2, 5]]⟩,
  ⟨[(2, 8), (4, 9)], 2, [16, 20], [[20, 21, 37], [16, 18, 21]]⟩,
  ⟨[(1, 8)], 2, [19, 24], [[23, 24, 38], [19, 20, 23]]⟩,
  ⟨[], 1, [22, 26], [[22, 24, 26]]⟩,
  ⟨[(0, 9)], 2, [25, 28], [[25, 26, 29], [28, 29, 42]]⟩,
  ⟨[(7, 9)], 2, [27], [[27, 28, 30]]⟩,
  ⟨[(5, 9)], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(6, 9)], 2, [8, 9], [[8, 10, 12], [9, 10, 46]]⟩,
  ⟨[(4, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 2), (1, 9), (2, 10), (3, 4), (4, 6), (5, 6), (6, 9), (7, 8), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 1124681, 4294986057, 272713, 306784585, 17377609, 17, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [14], [], [0], [], [0, 1], [], [], [2], [], [], [2, 4], [], [21], [], [], [], [12], [], [10], [], [], [8], [], [], [6, 8], [5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [21, 22], [6, 7, 8, 9, 10, 11, 12, 21, 22, 23, 24, 25, 26, 27], [2, 4, 20], [11, 12, 21, 22, 25, 26], [11, 12], [9, 10], [21, 22, 25], [6, 7, 8, 9, 10, 11, 12, 21, 22, 24, 25, 26, 27], [9, 10, 11, 12, 21, 22, 25, 26, 27], [6, 7, 8], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 4, 6, 7, 8, 9, 10, 11, 12, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 3], [13, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1706


open D1706
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1706
namespace Bench.D1782
namespace D1782
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 15), (1, 2), (1, 15), (1, 18), (2, 3), (2, 18), (3, 4), (3, 12), (3, 18), (3, 19), (4, 5), (4, 19), (4, 21), (5, 6), (5, 21), (6, 7), (6, 20), (6, 21), (7, 8), (7, 12), (7, 14), (7, 20), (8, 9), (8, 14), (9, 10), (9, 13), (9, 14), (10, 11), (10, 13), (10, 16), (10, 17), (11, 15), (11, 17), (12, 13), (12, 14), (12, 16), (12, 18), (12, 19), (12, 20), (13, 14), (13, 16), (15, 17), (15, 18), (16, 17), (16, 18), (17, 18), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [30, 31, 42], [[30, 31, 42]]⟩,
  ⟨[], 1, [35, 37], [[35, 37, 42]]⟩,
  ⟨[], 1, [38, 46], [[37, 38, 46]]⟩,
  ⟨[(1, 3)], 2, [32, 47], [[31, 32, 45], [45, 46, 47]]⟩,
  ⟨[(1, 4)], 1, [9, 10], [[9, 10, 38]]⟩,
  ⟨[(4, 5)], 1, [11, 39], [[9, 11, 39]]⟩,
  ⟨[], 1, [40, 48], [[39, 40, 48]]⟩,
  ⟨[(2, 7)], 1, [36, 41], [[35, 36, 41]]⟩,
  ⟨[(6, 8)], 2, [22, 23], [[21, 22, 36], [21, 23, 40]]⟩,
  ⟨[(0, 7), (6, 8)], 2, [26, 28], [[26, 27, 30], [27, 28, 41]]⟩,
  ⟨[(1, 8)], 1, [43, 44], [[43, 44, 47]]⟩,
  ⟨[(3, 9)], 2, [29, 33], [[33, 34, 43], [29, 32, 34]]⟩,
  ⟨[(4, 9)], 1, [6, 7], [[6, 7, 10]]⟩,
  ⟨[(3, 9)], 2, [3, 4], [[3, 5, 7], [4, 5, 44]]⟩,
  ⟨[(0, 9), (1, 10)], 2, [20, 24], [[24, 25, 28], [20, 22, 25]]⟩,
  ⟨[(4, 10)], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(1, 9)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(2, 9)], 1, [49, 50], [[48, 49, 50]]⟩,
  ⟨[(6, 9)], 2, [17, 19], [[17, 18, 23], [18, 19, 50]]⟩,
  ⟨[(5, 9), (6, 10)], 2, [8, 14], [[8, 11, 13], [13, 14, 49]]⟩,
  ⟨[(6, 9)], 2, [12, 15], [[15, 16, 19], [12, 14, 16]]⟩,
  ⟨[(0, 2), (1, 2), (2, 3), (3, 6), (4, 9), (5, 10), (6, 10), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 152211785, 4362569, 4, 2232586569, 4380070217, 33, 2121, 299337, 16713],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [7], [], [], [11], [], [], [11, 13], [], [], [2], [], [], [1], [], [], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 20, 22, 23], [], [4], [], [10], [], [], [9, 10], [], [17], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [15], [0, 1, 2, 3, 4, 5, 6, 9, 10, 18, 19, 20, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 19, 20, 22, 23], [0, 1, 2, 3, 4, 5, 6, 9, 10, 17, 18, 19, 20, 21, 22, 23, 28, 29], [11, 13, 24], [23], [0, 1, 2, 3, 5, 6, 22, 23], [9, 10, 18], [17, 29], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [7, 12], [25], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 13, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 5, 6], [2, 3], [0, 1, 5]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1782


open D1782
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1782
namespace Bench.D1810
namespace D1810
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 12), (1, 14), (1, 18), (1, 20), (2, 3), (2, 17), (2, 18), (3, 4), (3, 17), (4, 5), (4, 15), (4, 17), (5, 6), (5, 13), (5, 15), (6, 7), (6, 13), (7, 8), (7, 13), (7, 16), (8, 9), (8, 16), (9, 10), (9, 16), (9, 19), (10, 11), (10, 19), (11, 19), (11, 20), (12, 14), (12, 16), (12, 19), (12, 20), (13, 15), (13, 16), (14, 15), (14, 16), (14, 18), (15, 16), (15, 17), (15, 18), (16, 19), (17, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 40], [[33, 34, 40]]⟩,
  ⟨[(0, 2)], 1, [4, 5], [[4, 5, 33]]⟩,
  ⟨[], 1, [6, 41], [[5, 6, 41]]⟩,
  ⟨[(0, 3)], 2, [42, 44], [[39, 41, 44], [39, 40, 42]]⟩,
  ⟨[(2, 4)], 1, [7, 36], [[4, 7, 36]]⟩,
  ⟨[(4, 5)], 1, [0, 2], [[0, 2, 7]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(4, 5)], 2, [31, 35], [[35, 36, 47], [31, 32, 47]]⟩,
  ⟨[(0, 6)], 1, [3, 10], [[3, 6, 10]]⟩,
  ⟨[(2, 6)], 2, [9, 43], [[43, 44, 46], [9, 10, 46]]⟩,
  ⟨[(0, 6), (1, 7)], 2, [45], [[34, 35, 45]]⟩,
  ⟨[(5, 6)], 1, [29, 30], [[29, 30, 31]]⟩,
  ⟨[(5, 6)], 2, [26, 27], [[26, 28, 30], [27, 28, 45]]⟩,
  ⟨[(0, 7)], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(1, 7)], 2, [11, 14], [[11, 12, 15], [14, 15, 43]]⟩,
  ⟨[(3, 8)], 1, [37, 38], [[37, 38, 42]]⟩,
  ⟨[(3, 9)], 2, [13, 17], [[17, 18, 37], [13, 14, 18]]⟩,
  ⟨[(3, 9)], 1, [22, 23], [[22, 23, 38]]⟩,
  ⟨[(3, 10)], 2, [16, 19], [[19, 20, 22], [16, 17, 20]]⟩,
  ⟨[(0, 9), (3, 10)], 2, [21, 24], [[21, 23, 25], [24, 25, 27]]⟩,
  ⟨[(0, 4), (1, 2), (3, 7), (4, 8), (5, 8), (6, 7), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 141577, 33, 18697, 8988937, 521, 65, 287910153, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [], [21], [], [], [17], [], [10], [], [], [8, 10], [], [], [6], [], [3], [], [2, 3], [], [], [0], [], [0, 1], [], [], [11], [11, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27], [26], [2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 23, 24, 25, 26, 27], [21, 22], [5, 6], [2, 3, 4], [8, 9, 10, 15, 16, 17, 23, 25], [2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 23, 24, 25], [25], [2, 3, 4, 5, 6, 7], [8, 9, 10], [8, 9, 10, 15, 16, 17], [0, 1, 12], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1810


open D1810
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1810
namespace Bench.D1813
namespace D1813
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 15), (1, 17), (1, 20), (2, 3), (2, 20), (3, 4), (3, 13), (3, 14), (3, 20), (4, 5), (4, 13), (4, 19), (5, 6), (5, 19), (6, 7), (6, 16), (6, 19), (7, 8), (7, 16), (8, 9), (8, 16), (8, 18), (9, 10), (9, 12), (9, 18), (10, 11), (10, 12), (11, 12), (11, 17), (12, 15), (12, 17), (12, 18), (13, 14), (13, 16), (13, 19), (14, 15), (14, 16), (14, 20), (15, 16), (15, 17), (15, 18), (15, 20), (16, 18), (16, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 43], [[4, 5, 43]]⟩,
  ⟨[(0, 2)], 2, [31, 33], [[33, 34, 43], [31, 32, 34]]⟩,
  ⟨[], 0, [39, 40, 42], [[39, 40, 42]]⟩,
  ⟨[(5, 6)], 1, [36, 37], [[36, 37, 40]]⟩,
  ⟨[(6, 7)], 1, [10, 11], [[10, 11, 36]]⟩,
  ⟨[(4, 7)], 2, [12, 45], [[39, 41, 45], [11, 12, 41]]⟩,
  ⟨[(0, 7)], 2, [6], [[4, 6, 45]]⟩,
  ⟨[(3, 6), (5, 7)], 2, [35, 46], [[33, 35, 44], [42, 44, 46]]⟩,
  ⟨[(0, 6), (5, 7)], 2, [3, 7], [[3, 6, 8], [7, 8, 12]]⟩,
  ⟨[(5, 7)], 1, [24, 25], [[24, 25, 46]]⟩,
  ⟨[(0, 7)], 2, [23, 27], [[23, 25, 28], [27, 28, 35]]⟩,
  ⟨[(3, 8)], 1, [38, 47], [[37, 38, 47]]⟩,
  ⟨[(4, 9)], 2, [9, 15], [[14, 15, 38], [9, 10, 14]]⟩,
  ⟨[(2, 8), (3, 9)], 2, [26, 29], [[29, 30, 31], [26, 27, 30]]⟩,
  ⟨[(3, 9)], 1, [13, 17], [[13, 15, 17]]⟩,
  ⟨[(4, 9)], 2, [16, 19], [[16, 17, 20], [19, 20, 47]]⟩,
  ⟨[(0, 9)], 2, [18, 21], [[18, 19, 22], [21, 22, 24]]⟩,
  ⟨[(0, 1), (1, 6), (2, 5), (3, 5), (5, 6), (6, 9), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145040009, 1161, 2185, 17, 598665, 4, 35988105, 33417, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [26], [], [], [13], [], [], [], [13, 14], [], [8], [], [], [4], [], [], [2, 4], [], [0], [], [0, 1], [], [], [], [10], [], [6], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26], [10, 11], [20], [2, 3, 4, 7, 8, 9], [7, 8], [13, 14, 17, 18, 19], [2, 3, 4, 7, 8, 9, 20, 21], [13, 14, 19], [2, 3, 4, 7, 8, 9, 13, 14, 17, 18, 19, 20, 21, 22], [25, 26], [0, 1, 2, 3, 4, 7, 8, 9, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22], [17], [0, 1, 12], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1813


open D1813
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1813
noncomputable def D1679seed1_0 := weave 18 Bench.D1679.init Bench.D1680.init
noncomputable def D1679seed1_1 := weave 18 Bench.D1682.init Bench.D1705.init
noncomputable def D1679seed1_2 := weave 18 Bench.D1706.init Bench.D1782.init
noncomputable def D1679seed1_3 := weave 18 Bench.D1810.init Bench.D1813.init
noncomputable def D1679seed2_0 := weave 19 D1679seed1_0 D1679seed1_1
noncomputable def D1679seed2_1 := weave 19 D1679seed1_2 D1679seed1_3
noncomputable def D1679seed3_0 := weave 20 D1679seed2_0 D1679seed2_1
theorem D1679v0 : Verified Wide12x3.dims Wide12x3.wires D1679seed3_0 0 D1679seed3_0 := start _ _ _
theorem D1679ck8 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 8 D1679seed3_0 = true := by decide +kernel
theorem D1679v8 : Verified Wide12x3.dims Wide12x3.wires D1679seed3_0 8 (validMask Wide12x3.dims) := chunk_verified (n:=8) Wide12x3.good Wide12x3.perm D1679v0 D1679ck8
theorem D1679split3_0 : Full Wide12x2.dims Wide12x2.wires D1679seed2_0 8 ∧ Full Wide12x2.dims Wide12x2.wires D1679seed2_1 8 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D1679v8
theorem D1679split2_0 : Full Wide12x1.dims Wide12x1.wires D1679seed1_0 8 ∧ Full Wide12x1.dims Wide12x1.wires D1679seed1_1 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1679split3_0.1
theorem D1679split2_1 : Full Wide12x1.dims Wide12x1.wires D1679seed1_2 8 ∧ Full Wide12x1.dims Wide12x1.wires D1679seed1_3 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1679split3_0.2
theorem D1679split1_0 : Full gs net Bench.D1679.init 8 ∧ Full gs net Bench.D1680.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1679split2_0.1
theorem D1679split1_1 : Full gs net Bench.D1682.init 8 ∧ Full gs net Bench.D1705.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1679split2_0.2
theorem D1679split1_2 : Full gs net Bench.D1706.init 8 ∧ Full gs net Bench.D1782.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1679split2_1.1
theorem D1679split1_3 : Full gs net Bench.D1810.init 8 ∧ Full gs net Bench.D1813.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1679split2_1.2
theorem Bench.D1679.result : Certified Bench.D1679.D1679.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1679.program_ok routing D1679split1_0.1
#print axioms Bench.D1679.result
theorem Bench.D1680.result : Certified Bench.D1680.D1680.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1680.program_ok routing D1679split1_0.2
#print axioms Bench.D1680.result
theorem Bench.D1682.result : Certified Bench.D1682.D1682.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1682.program_ok routing D1679split1_1.1
#print axioms Bench.D1682.result
theorem Bench.D1705.result : Certified Bench.D1705.D1705.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1705.program_ok routing D1679split1_1.2
#print axioms Bench.D1705.result
theorem Bench.D1706.result : Certified Bench.D1706.D1706.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1706.program_ok routing D1679split1_2.1
#print axioms Bench.D1706.result
theorem Bench.D1782.result : Certified Bench.D1782.D1782.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1782.program_ok routing D1679split1_2.2
#print axioms Bench.D1782.result
theorem Bench.D1810.result : Certified Bench.D1810.D1810.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1810.program_ok routing D1679split1_3.1
#print axioms Bench.D1810.result
theorem Bench.D1813.result : Certified Bench.D1813.D1813.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1813.program_ok routing D1679split1_3.2
#print axioms Bench.D1813.result
