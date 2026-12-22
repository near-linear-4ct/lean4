import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D7265
namespace D7265
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 20), (1, 21), (2, 3), (2, 14), (2, 15), (2, 20), (3, 4), (3, 15), (4, 5), (4, 12), (4, 15), (4, 16), (5, 6), (5, 16), (6, 7), (6, 16), (6, 17), (7, 8), (7, 17), (7, 18), (8, 9), (8, 18), (9, 10), (9, 12), (9, 18), (9, 19), (10, 11), (10, 19), (11, 19), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (13, 19), (13, 20), (13, 21), (14, 15), (14, 20), (16, 17), (17, 18), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [42, 44, 49], [[42, 44, 49]]⟩,
  ⟨[(1, 2)], 1, [43, 50], [[43, 44, 50]]⟩,
  ⟨[(2, 3)], 1, [41, 46], [[41, 43, 46]]⟩,
  ⟨[(0, 4)], 2, [35, 40], [[34, 35, 41], [34, 40, 42]]⟩,
  ⟨[(0, 4)], 1, [7, 9], [[7, 9, 46]]⟩,
  ⟨[(2, 4)], 2, [3, 5], [[3, 4, 9], [4, 5, 50]]⟩,
  ⟨[(2, 4), (3, 5)], 2, [8, 36], [[35, 36, 45], [7, 8, 45]]⟩,
  ⟨[(0, 5)], 1, [27, 29], [[27, 29, 40]]⟩,
  ⟨[], 1, [26, 31], [[26, 29, 31]]⟩,
  ⟨[(1, 6)], 2, [30, 33], [[30, 31, 32], [32, 33, 49]]⟩,
  ⟨[], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(3, 6)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(0, 6)], 1, [13, 14], [[13, 14, 36]]⟩,
  ⟨[(4, 6)], 2, [6, 10], [[6, 8, 11], [10, 11, 14]]⟩,
  ⟨[(4, 7)], 1, [15, 37], [[13, 15, 37]]⟩,
  ⟨[], 1, [38, 47], [[37, 38, 47]]⟩,
  ⟨[(5, 9)], 2, [28, 48], [[38, 39, 48], [27, 28, 39]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 48]]⟩,
  ⟨[(5, 10)], 2, [18, 19], [[18, 20, 22], [19, 20, 47]]⟩,
  ⟨[(7, 9)], 2, [12, 16], [[12, 15, 17], [16, 17, 19]]⟩,
  ⟨[(5, 9), (8, 10)], 2, [21, 24], [[21, 23, 25], [24, 25, 28]]⟩,
  ⟨[(1, 2), (2, 6), (3, 4), (4, 5), (5, 8), (6, 7), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9289, 17179878473, 137, 265, 33865, 1119305, 8721481, 556078153, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [14], [], [], [], [22], [], [11], [], [], [11, 12], [], [], [2], [], [2, 3], [], [], [4], [], [], [0], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1], [], [], [18], [16, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [11, 12, 13, 20, 21], [11, 12, 13], [10], [2, 3, 5, 9, 10], [2, 3, 4, 5, 6, 7, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19], [11, 12, 13, 20, 21, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19, 26], [11, 12, 13, 20, 21, 22, 24, 25, 27], [11, 12, 13, 14, 20, 21, 22, 23, 24, 25, 27, 28], [21], [22, 24], [2, 3, 5], [4, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [14, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7265


open D7265
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7265
namespace Bench.D7287
namespace D7287
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 17), (1, 21), (2, 3), (2, 17), (3, 4), (3, 12), (3, 17), (3, 18), (4, 5), (4, 18), (4, 22), (5, 6), (5, 22), (6, 7), (6, 19), (6, 22), (7, 8), (7, 12), (7, 13), (7, 19), (8, 9), (8, 13), (9, 10), (9, 13), (9, 14), (10, 11), (10, 14), (10, 15), (10, 20), (11, 20), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (14, 15), (15, 16), (15, 20), (16, 17), (16, 20), (16, 21), (17, 21), (18, 19), (18, 22), (19, 22), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 37, 43], [[36, 37, 43]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 43]]⟩,
  ⟨[(0, 3)], 1, [35, 42], [[35, 36, 42]]⟩,
  ⟨[(2, 3)], 2, [26, 27], [[27, 28, 42], [26, 28, 30]]⟩,
  ⟨[(2, 4)], 1, [21, 22], [[21, 22, 35]]⟩,
  ⟨[(2, 4)], 2, [20, 24], [[24, 25, 27], [20, 22, 25]]⟩,
  ⟨[(1, 5)], 1, [38, 44], [[37, 38, 44]]⟩,
  ⟨[(0, 5)], 2, [32, 47], [[31, 32, 45], [44, 45, 47]]⟩,
  ⟨[], 1, [48, 53], [[47, 48, 53]]⟩,
  ⟨[(5, 6)], 2, [29, 34], [[29, 32, 33], [33, 34, 53]]⟩,
  ⟨[(0, 7)], 1, [39, 46], [[38, 39, 46]]⟩,
  ⟨[(7, 8)], 1, [9, 10], [[9, 10, 39]]⟩,
  ⟨[(8, 9)], 1, [11, 40], [[9, 11, 40]]⟩,
  ⟨[(2, 9)], 2, [23, 50], [[40, 41, 50], [21, 23, 41]]⟩,
  ⟨[(5, 9), (7, 10)], 2, [49], [[46, 48, 49]]⟩,
  ⟨[(5, 9)], 1, [17, 18], [[17, 18, 23]]⟩,
  ⟨[(7, 9)], 2, [19, 51], [[18, 19, 52], [50, 51, 52]]⟩,
  ⟨[(0, 10)], 1, [2], [[1, 2, 34]]⟩,
  ⟨[(5, 9)], 2, [0, 4], [[4, 5, 49], [0, 2, 5]]⟩,
  ⟨[(0, 9), (2, 10)], 2, [8, 14], [[13, 14, 51], [8, 11, 13]]⟩,
  ⟨[(5, 9)], 2, [12, 15], [[15, 16, 19], [12, 14, 16]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(1, 9), (2, 10), (3, 5), (4, 10), (5, 8), (6, 7), (7, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 4362569, 286429513, 2232586569, 274877907529, 17, 2121, 299337, 4380070217, 4, 16713],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [], [7], [], [0], [], [], [0, 1], [], [], [5], [], [], [3], [], [], [2, 3], [], [2, 3, 4, 5, 9, 10, 11, 13, 14, 15], [], [11], [], [25], [], [24, 25], [], [], [28], [], [], [18], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [2, 3, 4, 5, 9, 10, 11, 13, 14, 15, 26], [2, 3, 4, 5, 9, 10, 11, 13, 14, 15, 24, 25, 26, 27, 29], [2, 3, 4, 5, 9, 10, 11, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31], [], [0, 1, 16], [15], [2, 3, 4, 5, 9, 10, 13, 15], [24, 25, 27], [28, 30], [2, 3, 4, 5, 9, 10, 11, 13, 14, 15, 23, 24, 25, 26, 27, 28, 29, 30, 31], [21], [0, 1, 16, 17], [2, 3, 4, 5, 9, 10, 11, 13, 14, 15, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 6, 7, 12, 16, 17], [6, 7], [2, 3, 4, 5, 9, 10], [4, 5], [2, 3, 9], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7287


open D7287
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7287
namespace Bench.D7289
namespace D7289
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 16), (0, 17), (0, 22), (1, 2), (1, 21), (1, 22), (2, 3), (2, 21), (3, 4), (3, 20), (3, 21), (4, 5), (4, 19), (4, 20), (5, 6), (5, 19), (6, 7), (6, 12), (6, 14), (6, 19), (7, 8), (7, 14), (7, 15), (8, 9), (8, 15), (9, 10), (9, 13), (9, 15), (10, 11), (10, 12), (10, 13), (10, 16), (11, 16), (12, 13), (12, 14), (12, 16), (12, 17), (12, 18), (12, 19), (12, 20), (13, 14), (13, 15), (14, 15), (16, 17), (17, 18), (17, 22), (18, 20), (18, 21), (18, 22), (19, 20), (20, 21), (21, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [46, 47, 50], [[46, 47, 50]]⟩,
  ⟨[], 1, [49, 53], [[49, 50, 53]]⟩,
  ⟨[(1, 3)], 1, [3, 4], [[3, 4, 47]]⟩,
  ⟨[(1, 3)], 2, [0, 6], [[0, 4, 7], [6, 7, 53]]⟩,
  ⟨[(1, 4)], 1, [2, 45], [[2, 3, 45]]⟩,
  ⟨[(0, 4)], 2, [37, 39], [[37, 38, 45], [38, 39, 46]]⟩,
  ⟨[(2, 4)], 2, [41, 52], [[48, 49, 52], [39, 41, 48]]⟩,
  ⟨[(0, 5)], 1, [34], [[1, 2, 34]]⟩,
  ⟨[(2, 4)], 2, [30, 31], [[30, 33, 34], [31, 33, 37]]⟩,
  ⟨[(1, 5)], 1, [5, 9], [[5, 6, 9]]⟩,
  ⟨[(0, 5)], 2, [8, 11], [[11, 12, 52], [8, 9, 12]]⟩,
  ⟨[(1, 6)], 1, [32, 35], [[31, 32, 35]]⟩,
  ⟨[(6, 7)], 1, [27, 28], [[27, 28, 32]]⟩,
  ⟨[], 1, [29, 43], [[28, 29, 43]]⟩,
  ⟨[(6, 8)], 2, [36, 44], [[42, 43, 44], [35, 36, 42]]⟩,
  ⟨[(8, 9)], 1, [19, 20], [[19, 20, 36]]⟩,
  ⟨[(8, 9)], 2, [18, 24], [[18, 20, 23], [23, 24, 44]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [21, 51], [[19, 21, 40], [40, 41, 51]]⟩,
  ⟨[(1, 9)], 2, [10, 14], [[10, 11, 15], [14, 15, 51]]⟩,
  ⟨[(6, 9), (8, 10)], 2, [22, 25], [[22, 24, 26], [25, 26, 29]]⟩,
  ⟨[(1, 9), (8, 10)], 2, [13, 16], [[16, 17, 21], [13, 14, 17]]⟩,
  ⟨[(0, 3), (1, 3), (2, 5), (3, 6), (4, 9), (5, 10), (6, 10), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[599329, 306521377, 1123617, 17114401, 4, 8, 549756413217, 17697, 2337, 65, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [], [], [], [27], [], [18], [], [], [17, 18], [], [], [4], [], [1], [], [], [], [0, 1], [], [8], [], [], [2], [], [], [2, 3], [], [2, 3, 8, 9, 10, 11, 12, 13, 14, 15], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [2, 3, 8, 9, 10, 11, 12, 13], [10], [0, 1, 4, 5, 6, 7, 16, 17, 18, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 4, 5, 6, 7, 16, 17, 18, 22, 23, 25, 27, 28, 29, 30, 31], [], [0, 1, 6], [0, 1, 4, 5, 6, 7], [2, 3, 8, 9, 11, 13], [2, 3, 13], [8, 9], [26], [0, 1, 4, 5, 6, 7, 16, 17, 18, 22, 23, 27, 28, 29, 30, 31], [29], [0, 1, 4, 5, 6, 7, 23], [0, 1, 4, 5, 6, 7, 16, 17, 18, 22, 23], [0, 1, 4, 5, 6, 7, 16, 17, 18, 22, 23, 27, 28, 30], [4, 5], [16, 17, 18], [27, 28]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7289


open D7289
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7289
namespace Bench.D7564
namespace D7564
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 18), (3, 4), (3, 12), (3, 18), (4, 5), (4, 12), (4, 17), (5, 6), (5, 17), (6, 7), (6, 16), (6, 17), (7, 8), (7, 15), (7, 16), (8, 9), (8, 14), (8, 15), (9, 10), (9, 13), (9, 14), (9, 20), (10, 11), (10, 20), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (13, 19), (13, 20), (14, 15), (15, 16), (16, 17), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 35, 43], [[34, 35, 43]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 43]]⟩,
  ⟨[(0, 3)], 1, [33, 40], [[33, 34, 40]]⟩,
  ⟨[(2, 3)], 2, [22, 26], [[22, 23, 27], [26, 27, 40]]⟩,
  ⟨[(2, 4)], 1, [39, 41], [[33, 39, 41]]⟩,
  ⟨[(2, 4)], 2, [28, 47], [[41, 42, 47], [26, 28, 42]]⟩,
  ⟨[(0, 5)], 1, [19, 20], [[19, 20, 24]]⟩,
  ⟨[(1, 5)], 2, [21, 36], [[35, 36, 44], [20, 21, 44]]⟩,
  ⟨[(0, 6)], 1, [31, 32], [[31, 32, 47]]⟩,
  ⟨[(6, 7)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(2, 7)], 1, [38, 46], [[38, 39, 46]]⟩,
  ⟨[(2, 7)], 2, [0, 4], [[4, 5, 46], [0, 2, 5]]⟩,
  ⟨[(5, 8)], 1, [16, 17], [[16, 17, 21]]⟩,
  ⟨[(0, 8)], 2, [18, 37], [[17, 18, 45], [36, 37, 45]]⟩,
  ⟨[(2, 9)], 1, [9, 10], [[9, 10, 38]]⟩,
  ⟨[(2, 10)], 2, [8, 13], [[8, 9, 12], [12, 13, 37]]⟩,
  ⟨[(2, 9), (5, 10)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(5, 9), (8, 10)], 2, [11, 14], [[11, 13, 15], [14, 15, 18]]⟩,
  ⟨[(4, 9), (6, 10)], 2, [25, 29], [[29, 30, 32], [25, 28, 30]]⟩,
  ⟨[(0, 7), (1, 5), (2, 8), (3, 8), (5, 6), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 71911753, 8997193, 1132873, 149833, 8521, 17, 4, 273238345],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [13], [], [4], [], [], [4, 5], [], [6], [], [], [2], [], [], [2, 3], [], [], [11], [], [], [19], [], [], [23], [], [], [1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1], [2, 3, 6, 7, 9, 10, 11, 17, 18, 19, 23, 24, 25, 26, 27], [2, 3, 6, 7, 9, 10, 11, 17, 18, 19, 26, 27], [2, 3, 6, 7, 9, 10, 11, 17, 18], [2, 3, 6, 7, 9, 10], [6, 7], [4, 5, 8], [4, 5, 8, 12, 13, 14], [23, 24], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 22, 23, 24, 25, 26, 27], [21], [19, 26], [11, 18], [2, 3, 9], [12, 13], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7564


open D7564
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7564
namespace Bench.D7565
namespace D7565
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (1, 2), (1, 12), (1, 13), (2, 3), (2, 12), (3, 4), (3, 12), (3, 18), (4, 5), (4, 18), (5, 6), (5, 17), (5, 18), (6, 7), (6, 17), (6, 20), (7, 8), (7, 20), (8, 9), (8, 19), (8, 20), (9, 10), (9, 15), (9, 16), (9, 19), (10, 11), (10, 14), (10, 15), (11, 13), (11, 14), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (15, 16), (16, 17), (16, 19), (17, 18), (17, 19), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [24, 25, 30], [[24, 25, 30]]⟩,
  ⟨[(1, 2)], 1, [26, 41], [[25, 26, 41]]⟩,
  ⟨[(1, 3)], 1, [29, 40], [[29, 30, 40]]⟩,
  ⟨[(1, 3)], 2, [34, 36], [[35, 36, 41], [34, 35, 40]]⟩,
  ⟨[], 1, [37, 42], [[36, 37, 42]]⟩,
  ⟨[(2, 4)], 2, [27, 45], [[26, 27, 43], [42, 43, 45]]⟩,
  ⟨[(1, 5)], 1, [28, 32], [[28, 29, 32]]⟩,
  ⟨[(3, 5)], 2, [31, 33], [[31, 32, 39], [33, 34, 39]]⟩,
  ⟨[(2, 6)], 1, [38, 44], [[37, 38, 44]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 44]]⟩,
  ⟨[(1, 8)], 1, [46, 47], [[45, 46, 47]]⟩,
  ⟨[(7, 9)], 2, [13, 18], [[13, 14, 17], [17, 18, 46]]⟩,
  ⟨[(4, 8), (7, 9)], 2, [21, 23], [[21, 22, 27], [22, 23, 47]]⟩,
  ⟨[(7, 8)], 2, [16, 19], [[19, 20, 23], [16, 18, 20]]⟩,
  ⟨[(5, 9)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(2, 8)], 2, [0, 4], [[4, 5, 33], [0, 2, 5]]⟩,
  ⟨[(6, 9)], 1, [9, 10], [[9, 10, 38]]⟩,
  ⟨[(6, 10)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(1, 9), (6, 10)], 2, [8, 11], [[11, 12, 15], [8, 10, 12]]⟩,
  ⟨[(0, 8), (2, 6), (3, 9), (4, 10), (5, 10), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 4, 556345673, 36251977, 69806409, 18761, 1097, 4794697, 272713],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [6], [], [2], [], [2, 3], [], [], [1], [], [], [0, 1], [], [12], [], [], [9], [], [], [8, 9], [], [], [], [10], [], [], [27], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [19], [5, 6], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 26], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22], [0, 1, 2, 3, 4, 15, 16], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27], [25, 27], [26], [8, 9, 10, 11, 12, 13, 14, 20, 21], [10, 20], [0, 1, 15], [8, 9, 11, 12, 13, 14], [12, 13], [8, 9, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7565


open D7565
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7565
namespace Bench.D8024
namespace D8024
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 12), (0, 15), (0, 19), (1, 2), (1, 19), (1, 21), (2, 3), (2, 21), (3, 4), (3, 18), (3, 20), (3, 21), (4, 5), (4, 18), (5, 6), (5, 12), (5, 17), (5, 18), (6, 7), (6, 17), (7, 8), (7, 13), (7, 17), (8, 9), (8, 13), (8, 16), (9, 10), (9, 14), (9, 16), (9, 22), (10, 11), (10, 22), (11, 15), (11, 22), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (12, 20), (13, 16), (13, 17), (14, 15), (14, 16), (14, 22), (15, 22), (18, 20), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 34], [[1, 3, 34]]⟩,
  ⟨[(0, 1)], 1, [2, 38], [[2, 3, 38]]⟩,
  ⟨[(0, 2)], 1, [35, 49], [[34, 35, 49]]⟩,
  ⟨[(0, 2)], 2, [37, 48], [[46, 48, 49], [37, 38, 46]]⟩,
  ⟨[(2, 3)], 1, [39, 47], [[37, 39, 47]]⟩,
  ⟨[(3, 4)], 1, [36, 44], [[36, 39, 44]]⟩,
  ⟨[(4, 5)], 1, [40, 45], [[36, 40, 45]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 45]]⟩,
  ⟨[(4, 7)], 2, [22, 27], [[22, 23, 26], [26, 27, 44]]⟩,
  ⟨[(5, 7)], 1, [17, 18], [[17, 18, 40]]⟩,
  ⟨[(4, 7)], 2, [16, 20], [[20, 21, 24], [16, 18, 21]]⟩,
  ⟨[(1, 8)], 1, [4, 42], [[2, 4, 42]]⟩,
  ⟨[(4, 9)], 1, [19, 41], [[17, 19, 41]]⟩,
  ⟨[(4, 9)], 2, [50, 51], [[42, 43, 51], [41, 43, 50]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [25, 29], [[25, 27, 30], [29, 30, 47]]⟩,
  ⟨[(2, 9)], 2, [31], [[29, 31, 48]]⟩,
  ⟨[(5, 9)], 1, [52, 53], [[51, 52, 53]]⟩,
  ⟨[(3, 9)], 2, [11, 13], [[12, 13, 53], [11, 12, 50]]⟩,
  ⟨[(3, 9), (8, 10)], 2, [0, 7], [[0, 4, 6], [6, 7, 52]]⟩,
  ⟨[(8, 9)], 2, [5, 8], [[5, 7, 9], [8, 9, 13]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [28, 32], [[28, 31, 33], [32, 33, 35]]⟩,
  ⟨[(3, 9), (4, 10)], 2, [10, 14], [[10, 11, 15], [14, 15, 19]]⟩,
  ⟨[(0, 8), (1, 8), (2, 5), (3, 9), (4, 10), (5, 7), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 9520417, 575751457, 8, 139543841, 279841, 2337, 16, 4385, 129, 2186364193],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [], [], [6], [], [], [4], [], [], [], [4, 5], [], [0], [], [0, 1, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17], [], [0, 1], [], [19], [], [], [18, 19], [], [21], [], [], [], [12], [], [], [2], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [2, 3], [0, 1, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 23, 24], [0, 1, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [30], [0, 1, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 20], [4, 5, 6, 7, 8, 9, 10, 14, 15, 17], [17], [4, 5, 6, 7, 8, 10, 14, 17], [21, 22], [18, 19, 23], [0, 1, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30], [12, 13], [11], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30], [9], [4, 5, 6, 7, 8, 10], [6, 7], [4, 5, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D8024


open D8024
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D8024
namespace Bench.D8025
namespace D8025
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 12), (0, 15), (0, 19), (1, 2), (1, 19), (1, 21), (2, 3), (2, 21), (3, 4), (3, 18), (3, 20), (3, 21), (4, 5), (4, 18), (5, 6), (5, 12), (5, 17), (5, 18), (6, 7), (6, 17), (6, 22), (7, 8), (7, 22), (8, 9), (8, 13), (8, 16), (8, 22), (9, 10), (9, 14), (9, 16), (10, 11), (10, 14), (10, 15), (11, 15), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (12, 20), (13, 16), (13, 17), (13, 22), (14, 15), (14, 16), (17, 22), (18, 20), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 35], [[1, 3, 35]]⟩,
  ⟨[], 1, [32, 34], [[32, 34, 35]]⟩,
  ⟨[(0, 2)], 1, [2, 38], [[2, 3, 38]]⟩,
  ⟨[(0, 2)], 2, [33, 37], [[37, 38, 47], [33, 34, 47]]⟩,
  ⟨[], 0, [5, 7, 9], [[5, 7, 9]]⟩,
  ⟨[], 1, [8, 13], [[8, 9, 13]]⟩,
  ⟨[], 1, [12, 53], [[12, 13, 53]]⟩,
  ⟨[(5, 7)], 2, [6, 51], [[51, 52, 53], [6, 7, 52]]⟩,
  ⟨[(0, 8)], 2, [0, 42], [[2, 4, 42], [0, 4, 6]]⟩,
  ⟨[(0, 7)], 2, [43], [[42, 43, 51]]⟩,
  ⟨[(3, 7)], 1, [39, 48], [[37, 39, 48]]⟩,
  ⟨[(2, 7)], 2, [29, 31], [[29, 30, 33], [30, 31, 48]]⟩,
  ⟨[], 1, [25, 27], [[25, 27, 31]]⟩,
  ⟨[(2, 8)], 2, [26, 36], [[26, 27, 44], [36, 39, 44]]⟩,
  ⟨[(3, 8), (5, 9)], 2, [11, 41], [[41, 43, 50], [11, 12, 50]]⟩,
  ⟨[(5, 9)], 1, [40, 45], [[36, 40, 45]]⟩,
  ⟨[(5, 10)], 2, [18, 19], [[17, 19, 41], [17, 18, 40]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [28, 49], [[45, 46, 49], [26, 28, 46]]⟩,
  ⟨[(5, 9), (8, 10)], 2, [10, 14], [[10, 11, 15], [14, 15, 19]]⟩,
  ⟨[(8, 10)], 1, [21, 22], [[21, 22, 49]]⟩,
  ⟨[(5, 10)], 2, [20, 23], [[20, 22, 24], [23, 24, 28]]⟩,
  ⟨[(3, 10), (5, 11)], 2, [16], [[16, 18, 21]]⟩,
  ⟨[(1, 4), (2, 6), (3, 9), (4, 8), (5, 10), (6, 9), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 76629281, 1116816673, 8, 143738145, 279841, 2337, 16, 4385, 129, 4277537],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [], [], [21], [], [], [26], [], [], [], [25, 26], [], [4], [], [4, 5, 8, 11, 12, 19, 20, 21, 22, 23, 24, 25, 26], [], [4, 5], [], [0], [], [], [1], [], [], [], [1, 2], [], [], [15], [], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21, 22, 23, 24, 25, 26], [4, 5, 8, 9, 11, 12, 19, 20, 21, 22, 23, 24, 25, 26], [11, 12, 19, 20, 21, 22, 23, 24, 25, 26], [20], [19, 20, 21, 22, 23, 24, 25, 26], [13], [0, 1, 2, 3, 6, 7], [1, 2, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29], [15, 17], [0, 3], [12], [21, 22, 23, 24, 25, 26], [21, 23], [24, 25, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D8025


open D8025
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D8025
namespace Bench.D8028
namespace D8028
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 18), (1, 2), (1, 12), (2, 3), (2, 12), (2, 19), (3, 4), (3, 19), (4, 5), (4, 19), (4, 20), (5, 6), (5, 20), (6, 7), (6, 13), (6, 14), (6, 20), (7, 8), (7, 14), (7, 15), (8, 9), (8, 15), (8, 16), (9, 10), (9, 16), (9, 17), (10, 11), (10, 17), (10, 18), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (13, 19), (13, 20), (14, 15), (15, 16), (16, 17), (17, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [27, 28, 45], [[27, 28, 45]]⟩,
  ⟨[(0, 2)], 1, [23, 25], [[23, 25, 27]]⟩,
  ⟨[], 1, [24, 44], [[24, 25, 44]]⟩,
  ⟨[(0, 3)], 2, [35, 37], [[35, 36, 44], [36, 37, 45]]⟩,
  ⟨[(3, 4)], 1, [34, 43], [[34, 35, 43]]⟩,
  ⟨[(0, 4)], 2, [20, 21], [[20, 22, 24], [21, 22, 43]]⟩,
  ⟨[(1, 5)], 1, [26, 30], [[26, 28, 30]]⟩,
  ⟨[(3, 5)], 2, [31, 38], [[37, 38, 46], [30, 31, 46]]⟩,
  ⟨[(5, 6)], 1, [29, 32], [[29, 31, 32]]⟩,
  ⟨[], 1, [3], [[1, 3, 32]]⟩,
  ⟨[(5, 6)], 2, [2], [[2, 3, 38]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 7], [[4, 5, 7]]⟩,
  ⟨[], 1, [8, 39], [[7, 8, 39]]⟩,
  ⟨[(0, 8)], 2, [40, 41], [[33, 39, 41], [33, 34, 40]]⟩,
  ⟨[(1, 9)], 2, [16, 17], [[17, 18, 40], [16, 18, 21]]⟩,
  ⟨[(1, 8)], 2, [19, 47], [[17, 19, 42], [41, 42, 47]]⟩,
  ⟨[(8, 9)], 1, [14, 15], [[14, 15, 19]]⟩,
  ⟨[(8, 9)], 2, [11, 12], [[11, 13, 15], [12, 13, 47]]⟩,
  ⟨[(0, 9)], 2, [6, 9], [[9, 10, 12], [6, 8, 10]]⟩,
  ⟨[(0, 6), (1, 7), (2, 9), (3, 10), (4, 6), (5, 8), (6, 7), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 150097, 281169, 4278865, 34687569, 277957201, 8, 273, 8785],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [13], [], [12, 13], [], [], [1], [], [0, 1], [], [], [2], [], [], [], [2, 4], [], [8], [], [], [20], [], [], [26], [], [], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 21, 22, 23, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 21, 22, 23, 24, 25, 26, 27], [14], [11, 12, 13], [7], [0, 1, 2, 3, 4, 5, 6], [2, 4, 5], [8, 21], [20, 25], [26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 3]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D8028


open D8028
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D8028
noncomputable def D7265seed1_0 := weave 18 Bench.D7265.init Bench.D7287.init
noncomputable def D7265seed1_1 := weave 18 Bench.D7289.init Bench.D7564.init
noncomputable def D7265seed1_2 := weave 18 Bench.D7565.init Bench.D8024.init
noncomputable def D7265seed1_3 := weave 18 Bench.D8025.init Bench.D8028.init
noncomputable def D7265seed2_0 := weave 19 D7265seed1_0 D7265seed1_1
noncomputable def D7265seed2_1 := weave 19 D7265seed1_2 D7265seed1_3
noncomputable def D7265seed3_0 := weave 20 D7265seed2_0 D7265seed2_1
theorem D7265v0 : Verified Wide12x3.dims Wide12x3.wires D7265seed3_0 0 D7265seed3_0 := start _ _ _
theorem D7265ck8 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 8 D7265seed3_0 = true := by decide +kernel
theorem D7265v8 : Verified Wide12x3.dims Wide12x3.wires D7265seed3_0 8 (validMask Wide12x3.dims) := chunk_verified (n:=8) Wide12x3.good Wide12x3.perm D7265v0 D7265ck8
theorem D7265split3_0 : Full Wide12x2.dims Wide12x2.wires D7265seed2_0 8 ∧ Full Wide12x2.dims Wide12x2.wires D7265seed2_1 8 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D7265v8
theorem D7265split2_0 : Full Wide12x1.dims Wide12x1.wires D7265seed1_0 8 ∧ Full Wide12x1.dims Wide12x1.wires D7265seed1_1 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D7265split3_0.1
theorem D7265split2_1 : Full Wide12x1.dims Wide12x1.wires D7265seed1_2 8 ∧ Full Wide12x1.dims Wide12x1.wires D7265seed1_3 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D7265split3_0.2
theorem D7265split1_0 : Full gs net Bench.D7265.init 8 ∧ Full gs net Bench.D7287.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D7265split2_0.1
theorem D7265split1_1 : Full gs net Bench.D7289.init 8 ∧ Full gs net Bench.D7564.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D7265split2_0.2
theorem D7265split1_2 : Full gs net Bench.D7565.init 8 ∧ Full gs net Bench.D8024.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D7265split2_1.1
theorem D7265split1_3 : Full gs net Bench.D8025.init 8 ∧ Full gs net Bench.D8028.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D7265split2_1.2
theorem Bench.D7265.result : Certified Bench.D7265.D7265.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7265.program_ok routing D7265split1_0.1
#print axioms Bench.D7265.result
theorem Bench.D7287.result : Certified Bench.D7287.D7287.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7287.program_ok routing D7265split1_0.2
#print axioms Bench.D7287.result
theorem Bench.D7289.result : Certified Bench.D7289.D7289.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7289.program_ok routing D7265split1_1.1
#print axioms Bench.D7289.result
theorem Bench.D7564.result : Certified Bench.D7564.D7564.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7564.program_ok routing D7265split1_1.2
#print axioms Bench.D7564.result
theorem Bench.D7565.result : Certified Bench.D7565.D7565.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7565.program_ok routing D7265split1_2.1
#print axioms Bench.D7565.result
theorem Bench.D8024.result : Certified Bench.D8024.D8024.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D8024.program_ok routing D7265split1_2.2
#print axioms Bench.D8024.result
theorem Bench.D8025.result : Certified Bench.D8025.D8025.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D8025.program_ok routing D7265split1_3.1
#print axioms Bench.D8025.result
theorem Bench.D8028.result : Certified Bench.D8028.D8028.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D8028.program_ok routing D7265split1_3.2
#print axioms Bench.D8028.result
