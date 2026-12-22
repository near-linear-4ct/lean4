import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D1704
namespace D1704
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 18), (3, 4), (3, 14), (3, 15), (3, 18), (4, 5), (4, 15), (5, 6), (5, 15), (5, 19), (6, 7), (6, 19), (7, 8), (7, 16), (7, 19), (8, 9), (8, 16), (8, 17), (9, 10), (9, 17), (10, 11), (10, 12), (10, 17), (11, 12), (11, 20), (12, 13), (12, 16), (12, 17), (12, 20), (13, 14), (13, 16), (13, 18), (13, 20), (14, 15), (14, 16), (14, 18), (15, 16), (15, 19), (16, 17), (16, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 38, 42], [[36, 38, 42]]⟩,
  ⟨[(1, 2)], 1, [39, 47], [[38, 39, 47]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 47]]⟩,
  ⟨[(1, 4)], 1, [9, 11], [[9, 11, 42]]⟩,
  ⟨[(3, 4)], 2, [3, 6], [[6, 7, 11], [3, 4, 7]]⟩,
  ⟨[(3, 5)], 1, [10, 40], [[9, 10, 40]]⟩,
  ⟨[(0, 5)], 2, [37, 43], [[36, 37, 41], [40, 41, 43]]⟩,
  ⟨[(2, 6)], 2, [33, 35], [[32, 33, 37], [32, 35, 39]]⟩,
  ⟨[(1, 6)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(1, 6)], 2, [30], [[30, 31, 35]]⟩,
  ⟨[(5, 6)], 1, [34, 45], [[33, 34, 45]]⟩,
  ⟨[(6, 7)], 1, [28, 29], [[28, 29, 34]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 29]]⟩,
  ⟨[(6, 8)], 2, [22, 23], [[23, 24, 45], [22, 24, 26]]⟩,
  ⟨[(5, 8), (7, 9)], 2, [27], [[27, 28, 30]]⟩,
  ⟨[(7, 8)], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[(2, 8)], 2, [21, 44], [[43, 44, 46], [20, 21, 46]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 44]]⟩,
  ⟨[(8, 9)], 2, [14, 17], [[17, 18, 21], [14, 16, 18]]⟩,
  ⟨[(0, 9), (8, 10)], 2, [8, 12], [[8, 10, 13], [12, 13, 15]]⟩,
  ⟨[(0, 1), (1, 4), (2, 3), (3, 9), (4, 10), (5, 10), (6, 8), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[306860361, 4601827657, 585, 1097, 1200457, 17453385, 17, 69961, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [16], [], [23], [], [], [], [22, 23], [], [0], [], [0, 1], [], [], [3], [], [], [2, 3], [], [7], [], [], [10], [], [], [10, 11], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [7, 9, 10, 11, 12, 13], [10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 17, 19, 20, 21], [7, 9, 10, 11, 12, 13, 17], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 17, 19, 20, 21, 22, 23, 24, 27], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [21], [0, 1, 2, 3, 4, 5, 6, 20, 21], [22, 23, 24], [0, 1, 2, 3, 4, 5, 6], [0, 1, 4], [7, 9], [2, 3, 6], [16, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1704


open D1704
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1704
namespace Bench.D1726
namespace D1726
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 14), (1, 17), (1, 21), (2, 3), (2, 17), (3, 4), (3, 17), (3, 18), (4, 5), (4, 18), (5, 6), (5, 16), (5, 18), (6, 7), (6, 16), (7, 8), (7, 16), (7, 20), (8, 9), (8, 15), (8, 19), (8, 20), (9, 10), (9, 13), (9, 15), (10, 11), (10, 13), (11, 13), (11, 21), (12, 16), (12, 17), (12, 18), (12, 19), (12, 20), (13, 14), (13, 15), (13, 21), (14, 15), (14, 17), (14, 21), (15, 17), (15, 19), (16, 18), (16, 20), (17, 18), (17, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [24, 25, 50], [[24, 25, 50]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 50]]⟩,
  ⟨[], 1, [33, 47], [[33, 37, 47]]⟩,
  ⟨[(1, 3)], 2, [19, 20], [[19, 21, 25], [20, 21, 47]]⟩,
  ⟨[(1, 4)], 1, [35, 46], [[33, 35, 46]]⟩,
  ⟨[(2, 5)], 2, [48, 49], [[34, 36, 49], [34, 35, 48]]⟩,
  ⟨[], 1, [44, 45], [[44, 45, 49]]⟩,
  ⟨[(5, 6)], 1, [41, 42], [[41, 42, 44]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 42]]⟩,
  ⟨[(6, 8)], 1, [38, 39], [[38, 39, 41]]⟩,
  ⟨[(7, 9)], 2, [6, 40], [[4, 6, 43], [38, 40, 43]]⟩,
  ⟨[(0, 8), (5, 9)], 2, [23], [[23, 24, 45]]⟩,
  ⟨[], 2, [22, 27], [[22, 23, 28], [27, 28, 39]]⟩,
  ⟨[(5, 8)], 1, [31, 32], [[31, 32, 40]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(0, 8)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(6, 8)], 1, [3, 8], [[3, 5, 8]]⟩,
  ⟨[(4, 8)], 2, [7, 11], [[7, 8, 10], [10, 11, 48]]⟩,
  ⟨[(0, 8), (5, 9)], 2, [26, 29], [[26, 27, 30], [29, 30, 31]]⟩,
  ⟨[(5, 9)], 1, [9, 13], [[9, 11, 13]]⟩,
  ⟨[(2, 9)], 2, [12, 15], [[15, 16, 46], [12, 13, 16]]⟩,
  ⟨[(1, 9)], 2, [14, 17], [[14, 15, 18], [17, 18, 20]]⟩,
  ⟨[(0, 6), (1, 4), (2, 6), (3, 6), (5, 9), (6, 10), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[8589972105, 139088521, 17, 9065097, 37513, 33, 2185, 17453705, 2249353, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [10], [], [9], [], [7, 9], [], [], [4], [], [], [3, 4], [], [0], [], [0, 1], [], [], [], [], [25], [], [], [13], [], [5], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [2, 3, 4, 7, 8, 9, 23, 24], [2, 3, 4, 24], [0, 1, 25, 26, 27, 28, 29], [0, 1, 26, 27], [0, 1, 2, 3, 4, 7, 8, 9, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [13, 14], [0, 1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 7, 8, 9, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [19], [10, 16], [0, 1, 2, 3, 4, 7, 8, 9, 15, 21, 22, 23, 24, 25, 26, 27, 28, 29], [15], [2, 3, 4], [0, 1, 26], [7, 8, 9], [0, 1, 2, 3, 4, 7, 8, 9, 22, 23, 24, 25, 26, 27, 28, 29], [25, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1726


open D1726
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1726
namespace Bench.D1727
namespace D1727
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 16), (3, 4), (3, 13), (3, 16), (4, 5), (4, 13), (5, 6), (5, 13), (5, 14), (6, 7), (6, 12), (6, 14), (7, 8), (7, 12), (7, 17), (8, 9), (8, 17), (8, 19), (9, 10), (9, 19), (9, 21), (10, 11), (10, 21), (11, 18), (11, 20), (11, 21), (12, 14), (12, 15), (12, 17), (12, 18), (13, 14), (13, 15), (13, 16), (14, 15), (15, 16), (15, 18), (16, 18), (17, 18), (17, 19), (17, 20), (18, 20), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 36, 42], [[34, 36, 42]]⟩,
  ⟨[], 1, [41, 43], [[41, 42, 43]]⟩,
  ⟨[(0, 3)], 1, [33, 40], [[33, 34, 40]]⟩,
  ⟨[(2, 3)], 2, [37, 39], [[38, 39, 41], [37, 38, 40]]⟩,
  ⟨[(1, 4)], 1, [35, 44], [[35, 36, 44]]⟩,
  ⟨[], 1, [46, 47], [[44, 46, 47]]⟩,
  ⟨[(5, 6)], 1, [45, 48], [[45, 46, 48]]⟩,
  ⟨[(6, 7)], 1, [23, 24], [[23, 24, 45]]⟩,
  ⟨[(4, 8)], 2, [19, 20], [[19, 21, 23], [20, 21, 35]]⟩,
  ⟨[(2, 7)], 2, [16, 18], [[16, 17, 20], [17, 18, 33]]⟩,
  ⟨[(3, 7)], 2, [13, 14], [[14, 15, 37], [13, 15, 18]]⟩,
  ⟨[(5, 8)], 1, [30, 31], [[30, 31, 47]]⟩,
  ⟨[(6, 8)], 2, [32, 49], [[31, 32, 50], [48, 49, 50]]⟩,
  ⟨[(6, 9)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(0, 8)], 2, [0, 4], [[0, 2, 5], [4, 5, 43]]⟩,
  ⟨[(6, 9)], 1, [26, 27], [[26, 27, 49]]⟩,
  ⟨[(0, 9)], 2, [25, 28], [[25, 27, 29], [28, 29, 32]]⟩,
  ⟨[(0, 9), (4, 10)], 2, [22], [[22, 24, 26]]⟩,
  ⟨[(5, 9)], 1, [11, 12], [[11, 12, 14]]⟩,
  ⟨[(1, 9)], 2, [8, 10], [[8, 9, 12], [9, 10, 39]]⟩,
  ⟨[(6, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(0, 8), (1, 9), (2, 10), (3, 6), (4, 9), (5, 7), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[141641, 585, 35145, 17180010825, 17, 2173257, 4, 17377609, 2454268233, 139012425],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [9], [], [0], [], [], [0, 1], [], [2], [], [2, 4], [], [], [], [16], [], [17], [], [], [19], [], [], [5], [], [], [6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [6, 7], [16, 18], [], [17, 20], [0, 1, 2, 3, 4, 9, 10, 15, 16, 18, 25, 26, 27, 28, 29], [2, 4, 15], [2, 4, 15, 16, 18, 26, 27], [0, 1, 3], [16, 18, 27], [0, 1, 2, 3, 4, 15, 16, 18, 25, 26, 27], [0, 1, 2, 3, 4, 9, 10, 15, 16, 18, 25, 26, 27, 28], [9, 10], [0, 1, 2, 3, 4, 9, 10, 15, 16, 17, 18, 20, 24, 25, 26, 27, 28, 29], [19, 21], [5, 6, 7, 8, 12, 13, 19, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [5, 6, 7, 8, 12, 13], [5, 8], [6, 7, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1727


open D1727
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1727
namespace Bench.D1740
namespace D1740
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 22), (1, 2), (1, 20), (1, 22), (2, 3), (2, 20), (3, 4), (3, 16), (3, 19), (3, 20), (4, 5), (4, 17), (4, 19), (5, 6), (5, 17), (6, 7), (6, 17), (6, 18), (7, 8), (7, 12), (7, 16), (7, 18), (8, 9), (8, 12), (9, 10), (9, 12), (9, 13), (10, 11), (10, 13), (11, 13), (11, 21), (11, 22), (12, 13), (12, 15), (12, 16), (13, 15), (13, 21), (14, 15), (14, 16), (14, 20), (14, 21), (14, 22), (15, 16), (15, 21), (16, 18), (16, 19), (16, 20), (17, 18), (17, 19), (18, 19), (20, 22), (21, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [39, 40, 44], [[39, 40, 44]]⟩,
  ⟨[(0, 2)], 1, [42, 45], [[39, 42, 45]]⟩,
  ⟨[(0, 3)], 1, [35, 36], [[35, 36, 44]]⟩,
  ⟨[(0, 4)], 2, [34, 38], [[34, 35, 37], [37, 38, 45]]⟩,
  ⟨[(2, 4)], 1, [43, 53], [[42, 43, 53]]⟩,
  ⟨[(2, 4)], 2, [31, 33], [[32, 33, 53], [31, 32, 38]]⟩,
  ⟨[(1, 4), (2, 5)], 2, [48, 52], [[40, 41, 48], [41, 43, 52]]⟩,
  ⟨[(3, 5)], 1, [27, 28], [[27, 28, 34]]⟩,
  ⟨[(0, 6)], 1, [21, 22], [[21, 22, 36]]⟩,
  ⟨[(5, 7)], 2, [20, 24], [[24, 25, 27], [20, 21, 25]]⟩,
  ⟨[(5, 7)], 1, [23, 46], [[22, 23, 46]]⟩,
  ⟨[], 1, [47, 51], [[46, 47, 51]]⟩,
  ⟨[(4, 9)], 2, [10, 11], [[9, 10, 47], [9, 11, 48]]⟩,
  ⟨[(0, 8), (1, 9)], 2, [26, 29], [[29, 30, 31], [26, 28, 30]]⟩,
  ⟨[(2, 9)], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(3, 8)], 2, [0, 4], [[4, 5, 52], [0, 2, 5]]⟩,
  ⟨[(1, 8)], 2, [3, 6], [[3, 4, 7], [6, 7, 11]]⟩,
  ⟨[(7, 9)], 1, [17, 19], [[17, 19, 23]]⟩,
  ⟨[(4, 9)], 2, [18, 50], [[18, 19, 49], [49, 50, 51]]⟩,
  ⟨[(0, 9)], 2, [8, 13], [[8, 10, 14], [13, 14, 50]]⟩,
  ⟨[(0, 9)], 2, [12, 15], [[15, 16, 18], [12, 13, 16]]⟩,
  ⟨[(0, 1), (1, 8), (2, 7), (3, 8), (4, 9), (5, 10), (6, 9), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2265417, 286429513, 584117817673, 34362003785, 585, 8521, 561481, 1097, 17, 4916941129, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [], [10], [], [7], [], [], [], [7, 8], [], [], [2], [], [1], [], [0, 1], [], [], [], [0, 1, 2, 3, 4, 5, 6, 14, 16, 17], [6], [], [19], [], [18, 19], [], [], [13], [12, 13], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [18, 19, 21], [], [0, 1, 2, 3, 4, 5, 6, 14, 16, 17, 20], [18, 19, 21, 27], [12, 13, 25], [], [0, 1, 2, 3, 4, 5, 6, 14, 16, 17, 20, 29, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 15, 16, 17, 20, 22, 29, 31], [12, 13, 18, 19, 21, 25, 27, 28, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 20, 22, 23, 29, 31], [0, 1, 2, 3, 4, 5, 6, 14, 16, 17, 20, 29], [12, 13, 18, 19, 21, 25, 27, 28], [0, 1, 2, 3, 4, 5, 14, 16], [14], [7, 8, 15], [0, 1, 4], [2, 3], [0, 1, 2, 3, 4, 5], [9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1740


open D1740
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1740
namespace Bench.D1808
namespace D1808
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 14), (1, 17), (1, 18), (1, 20), (2, 3), (2, 20), (3, 4), (3, 13), (3, 20), (4, 5), (4, 12), (4, 13), (5, 6), (5, 12), (6, 7), (6, 12), (6, 16), (7, 8), (7, 15), (7, 16), (8, 9), (8, 15), (9, 10), (9, 15), (9, 19), (10, 11), (10, 19), (11, 17), (11, 19), (12, 13), (12, 16), (13, 14), (13, 16), (13, 20), (14, 16), (14, 18), (14, 20), (15, 16), (15, 19), (16, 18), (16, 19), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 37, 40], [[35, 37, 40]]⟩,
  ⟨[(0, 2)], 1, [36, 38], [[35, 36, 38]]⟩,
  ⟨[(0, 3)], 1, [4, 7], [[4, 7, 40]]⟩,
  ⟨[(0, 4)], 2, [6, 43], [[4, 6, 39], [38, 39, 43]]⟩,
  ⟨[(0, 4)], 1, [3, 9], [[3, 7, 9]]⟩,
  ⟨[(1, 4)], 2, [8, 11], [[11, 12, 37], [8, 9, 12]]⟩,
  ⟨[(0, 5)], 1, [44, 47], [[43, 44, 47]]⟩,
  ⟨[(3, 5)], 2, [5, 46], [[45, 46, 47], [5, 6, 45]]⟩,
  ⟨[(2, 6)], 1, [33, 34], [[33, 34, 36]]⟩,
  ⟨[(0, 7)], 2, [10, 14], [[10, 11, 15], [14, 15, 33]]⟩,
  ⟨[(3, 7)], 1, [41, 42], [[41, 42, 44]]⟩,
  ⟨[(7, 8)], 1, [22, 23], [[22, 23, 41]]⟩,
  ⟨[(0, 8)], 2, [18, 19], [[19, 20, 34], [18, 20, 23]]⟩,
  ⟨[(2, 9)], 1, [31, 32], [[31, 32, 46]]⟩,
  ⟨[(9, 10)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(5, 9)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 8), (3, 9)], 2, [13, 16], [[16, 17, 19], [13, 14, 17]]⟩,
  ⟨[(7, 9)], 1, [27, 28], [[27, 28, 42]]⟩,
  ⟨[(5, 9)], 2, [26, 29], [[26, 28, 30], [29, 30, 32]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [21, 24], [[24, 25, 27], [21, 22, 25]]⟩,
  ⟨[(0, 3), (2, 4), (3, 6), (4, 8), (5, 7), (6, 8), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17673, 2313, 17, 4531465, 1123593, 4, 65, 287646985, 129],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [7], [], [], [], [22], [], [], [21, 22], [], [], [14], [], [6], [], [5, 6], [], [], [], [11], [], [1], [], [0, 1], [], [], [2], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3], [14, 15], [5, 6, 10], [20, 21, 22, 25, 27], [5, 6, 10, 14, 15, 16], [20, 21, 22], [5, 6, 10, 14, 15, 16, 20, 21, 22, 25, 26, 27], [23], [25], [11, 12], [0, 1, 4], [5, 6, 10, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 4, 11, 12, 13], [7, 18], [0, 1, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1808


open D1808
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1808
namespace Bench.D1809
namespace D1809
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 13), (1, 18), (2, 3), (2, 13), (3, 4), (3, 12), (3, 13), (4, 5), (4, 12), (5, 6), (5, 12), (5, 16), (6, 7), (6, 16), (7, 8), (7, 16), (7, 17), (8, 9), (8, 17), (8, 20), (9, 10), (9, 20), (10, 11), (10, 14), (10, 15), (10, 19), (10, 20), (11, 18), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 15), (13, 18), (13, 19), (14, 15), (14, 17), (14, 20), (15, 19), (16, 17), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [28, 29, 44], [[28, 29, 44]]⟩,
  ⟨[], 1, [38, 40], [[38, 40, 44]]⟩,
  ⟨[(1, 3)], 1, [26, 32], [[26, 29, 32]]⟩,
  ⟨[(1, 3)], 2, [31, 39], [[39, 40, 47], [31, 32, 47]]⟩,
  ⟨[(0, 4)], 1, [27, 41], [[27, 28, 41]]⟩,
  ⟨[(4, 5)], 1, [30, 43], [[27, 30, 43]]⟩,
  ⟨[(5, 6)], 1, [24, 25], [[24, 25, 30]]⟩,
  ⟨[(5, 7)], 1, [42, 46], [[42, 43, 46]]⟩,
  ⟨[(5, 7)], 2, [21, 22], [[22, 23, 46], [21, 23, 25]]⟩,
  ⟨[(3, 8)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(0, 7)], 2, [0, 4], [[4, 5, 39], [0, 2, 5]]⟩,
  ⟨[(2, 7), (4, 8)], 2, [33, 34], [[34, 35, 41], [33, 35, 38]]⟩,
  ⟨[(4, 8)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(7, 8)], 2, [6, 9], [[6, 7, 10], [9, 10, 33]]⟩,
  ⟨[(4, 8), (5, 9)], 2, [37], [[34, 37, 42]]⟩,
  ⟨[], 1, [36, 45], [[36, 37, 45]]⟩,
  ⟨[(3, 8)], 2, [18, 19], [[18, 20, 22], [19, 20, 45]]⟩,
  ⟨[(5, 9)], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(3, 9)], 2, [11, 15], [[14, 15, 36], [11, 12, 14]]⟩,
  ⟨[(5, 9)], 2, [13, 16], [[13, 15, 17], [16, 17, 19]]⟩,
  ⟨[(0, 2), (1, 7), (2, 4), (4, 5), (5, 9), (6, 10), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 17, 153430345, 287648073, 35145, 1124681, 4, 556083529, 8726857],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [15], [], [11], [], [], [9, 11], [], [4], [], [3, 4], [], [], [0], [], [0, 1], [], [], [5], [], [], [18], [], [], [], [], [18, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [25], [9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 17, 18, 19, 20, 21, 22], [2, 3, 4], [0, 1, 2, 3, 4, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 26, 27], [22], [5, 17, 18, 19, 20, 21], [18, 20, 21], [27], [0, 1, 6], [5, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1809


open D1809
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1809
namespace Bench.D1812
namespace D1812
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 14), (1, 17), (1, 20), (2, 3), (2, 15), (2, 17), (3, 4), (3, 15), (4, 5), (4, 15), (4, 18), (5, 6), (5, 18), (6, 7), (6, 16), (6, 18), (7, 8), (7, 16), (8, 9), (8, 13), (8, 16), (8, 19), (9, 10), (9, 12), (9, 19), (10, 11), (10, 12), (11, 12), (11, 20), (12, 14), (12, 19), (12, 20), (13, 14), (13, 16), (13, 18), (13, 19), (14, 17), (14, 18), (14, 19), (14, 20), (15, 17), (15, 18), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 39, 42], [[36, 39, 42]]⟩,
  ⟨[(1, 2)], 1, [23, 25], [[23, 25, 39]]⟩,
  ⟨[], 1, [22, 28], [[22, 25, 28]]⟩,
  ⟨[(1, 3)], 2, [27, 33], [[33, 34, 42], [27, 28, 34]]⟩,
  ⟨[], 1, [35, 43], [[33, 35, 43]]⟩,
  ⟨[(4, 5)], 1, [31, 32], [[31, 32, 35]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(4, 5)], 2, [0, 4], [[4, 6, 43], [0, 2, 6]]⟩,
  ⟨[(0, 6)], 1, [38, 41], [[36, 38, 41]]⟩,
  ⟨[(0, 6)], 2, [5, 47], [[40, 41, 47], [4, 5, 40]]⟩,
  ⟨[(3, 6), (4, 7)], 2, [26, 29], [[29, 30, 31], [26, 27, 30]]⟩,
  ⟨[(0, 6), (2, 7)], 2, [24, 46], [[37, 38, 46], [23, 24, 37]]⟩,
  ⟨[(3, 7)], 1, [3, 9], [[3, 5, 9]]⟩,
  ⟨[(4, 7)], 2, [8, 45], [[8, 9, 44], [44, 45, 47]]⟩,
  ⟨[], 1, [13, 14], [[13, 14, 45]]⟩,
  ⟨[(7, 9)], 2, [7, 10], [[7, 8, 11], [10, 11, 13]]⟩,
  ⟨[(7, 9)], 1, [12, 16], [[12, 14, 16]]⟩,
  ⟨[(3, 9)], 2, [15, 18], [[18, 19, 46], [15, 16, 19]]⟩,
  ⟨[(6, 9)], 2, [17, 20], [[20, 21, 24], [17, 18, 21]]⟩,
  ⟨[(0, 5), (1, 4), (2, 8), (3, 7), (4, 7), (5, 6), (6, 9), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[139629705, 9606281, 17, 265, 300169, 33, 17545, 34772105, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [19], [], [], [10], [], [5], [], [5, 6], [], [], [4], [], [], [3, 4], [], [1], [], [], [0, 1], [], [], [], [25], [], [14], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 23, 24, 25, 26, 27], [24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17], [0, 1, 12], [0, 1, 2, 3, 4, 11, 12], [26], [16], [5, 6, 7, 8, 9, 10, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 26, 27], [18, 19], [8, 10], [5, 6, 7], [2, 3, 4], [5, 6, 7, 8, 9, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1812


open D1812
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1812
namespace Bench.D1824
namespace D1824
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 12), (1, 19), (2, 3), (2, 12), (3, 4), (3, 12), (3, 16), (4, 5), (4, 16), (4, 17), (5, 6), (5, 17), (6, 7), (6, 15), (6, 17), (7, 8), (7, 14), (7, 15), (7, 18), (8, 9), (8, 18), (8, 20), (9, 10), (9, 20), (10, 11), (10, 13), (10, 20), (11, 13), (11, 19), (12, 13), (12, 16), (12, 19), (13, 14), (13, 16), (13, 18), (13, 19), (13, 20), (14, 15), (14, 16), (14, 18), (15, 16), (15, 17), (16, 17), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[], 1, [31, 39], [[31, 32, 39]]⟩,
  ⟨[], 1, [33, 35], [[33, 35, 39]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 35], [0, 2, 5]]⟩,
  ⟨[(0, 3)], 1, [34, 37], [[33, 34, 37]]⟩,
  ⟨[(1, 4)], 1, [28, 29], [[28, 29, 31]]⟩,
  ⟨[(1, 5)], 1, [36, 42], [[36, 37, 42]]⟩,
  ⟨[(1, 6)], 1, [30, 40], [[29, 30, 40]]⟩,
  ⟨[(5, 6)], 2, [43, 47], [[36, 38, 43], [38, 40, 47]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 47]]⟩,
  ⟨[(6, 8)], 2, [19, 20], [[20, 22, 43], [19, 22, 24]]⟩,
  ⟨[(3, 8)], 1, [9, 10], [[9, 10, 34]]⟩,
  ⟨[(0, 9)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(1, 8), (3, 9)], 2, [21, 44], [[41, 42, 44], [20, 21, 41]]⟩,
  ⟨[], 1, [45, 46], [[44, 45, 46]]⟩,
  ⟨[(8, 10)], 2, [16, 18], [[17, 18, 45], [16, 17, 21]]⟩,
  ⟨[(0, 9), (8, 10)], 2, [8, 13], [[8, 10, 12], [12, 13, 46]]⟩,
  ⟨[(8, 9)], 2, [11, 14], [[11, 13, 15], [14, 15, 18]]⟩,
  ⟨[(5, 9), (6, 10)], 2, [23, 26], [[26, 27, 30], [23, 25, 27]]⟩,
  ⟨[(0, 2), (2, 3), (3, 8), (4, 5), (5, 6), (6, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 612976969, 1132873, 149833, 1097, 8521, 4278601, 4, 34163017],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [24], [], [12], [], [11, 12], [], [], [4], [], [], [2], [], [], [2, 3], [], [], [7], [], [], [15], [], [], [1], [], [], [0, 1], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22], [11, 12, 13], [23, 24], [0, 1, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20], [0, 1, 15, 16, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25], [0, 1, 19], [7, 10], [2, 3, 4, 5, 6, 7, 8, 9, 10], [14], [2, 3, 4, 5, 6, 8], [2, 3, 6], [4, 5], [15, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1824


open D1824
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1824
noncomputable def D1704seed1_0 := weave 18 Bench.D1704.init Bench.D1726.init
noncomputable def D1704seed1_1 := weave 18 Bench.D1727.init Bench.D1740.init
noncomputable def D1704seed1_2 := weave 18 Bench.D1808.init Bench.D1809.init
noncomputable def D1704seed1_3 := weave 18 Bench.D1812.init Bench.D1824.init
noncomputable def D1704seed2_0 := weave 19 D1704seed1_0 D1704seed1_1
noncomputable def D1704seed2_1 := weave 19 D1704seed1_2 D1704seed1_3
noncomputable def D1704seed3_0 := weave 20 D1704seed2_0 D1704seed2_1
theorem D1704v0 : Verified Wide12x3.dims Wide12x3.wires D1704seed3_0 0 D1704seed3_0 := start _ _ _
theorem D1704ck7 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 7 D1704seed3_0 = true := by decide +kernel
theorem D1704v7 : Verified Wide12x3.dims Wide12x3.wires D1704seed3_0 7 (validMask Wide12x3.dims) := chunk_verified (n:=7) Wide12x3.good Wide12x3.perm D1704v0 D1704ck7
theorem D1704split3_0 : Full Wide12x2.dims Wide12x2.wires D1704seed2_0 7 ∧ Full Wide12x2.dims Wide12x2.wires D1704seed2_1 7 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D1704v7
theorem D1704split2_0 : Full Wide12x1.dims Wide12x1.wires D1704seed1_0 7 ∧ Full Wide12x1.dims Wide12x1.wires D1704seed1_1 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1704split3_0.1
theorem D1704split2_1 : Full Wide12x1.dims Wide12x1.wires D1704seed1_2 7 ∧ Full Wide12x1.dims Wide12x1.wires D1704seed1_3 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1704split3_0.2
theorem D1704split1_0 : Full gs net Bench.D1704.init 7 ∧ Full gs net Bench.D1726.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1704split2_0.1
theorem D1704split1_1 : Full gs net Bench.D1727.init 7 ∧ Full gs net Bench.D1740.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1704split2_0.2
theorem D1704split1_2 : Full gs net Bench.D1808.init 7 ∧ Full gs net Bench.D1809.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1704split2_1.1
theorem D1704split1_3 : Full gs net Bench.D1812.init 7 ∧ Full gs net Bench.D1824.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1704split2_1.2
theorem Bench.D1704.result : Certified Bench.D1704.D1704.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1704.program_ok routing D1704split1_0.1
#print axioms Bench.D1704.result
theorem Bench.D1726.result : Certified Bench.D1726.D1726.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1726.program_ok routing D1704split1_0.2
#print axioms Bench.D1726.result
theorem Bench.D1727.result : Certified Bench.D1727.D1727.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1727.program_ok routing D1704split1_1.1
#print axioms Bench.D1727.result
theorem Bench.D1740.result : Certified Bench.D1740.D1740.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1740.program_ok routing D1704split1_1.2
#print axioms Bench.D1740.result
theorem Bench.D1808.result : Certified Bench.D1808.D1808.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1808.program_ok routing D1704split1_2.1
#print axioms Bench.D1808.result
theorem Bench.D1809.result : Certified Bench.D1809.D1809.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1809.program_ok routing D1704split1_2.2
#print axioms Bench.D1809.result
theorem Bench.D1812.result : Certified Bench.D1812.D1812.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1812.program_ok routing D1704split1_3.1
#print axioms Bench.D1812.result
theorem Bench.D1824.result : Certified Bench.D1824.D1824.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1824.program_ok routing D1704split1_3.2
#print axioms Bench.D1824.result
