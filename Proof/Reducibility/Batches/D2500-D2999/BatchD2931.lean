import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D2931
namespace D2931
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 13), (1, 2), (1, 13), (2, 3), (2, 13), (2, 14), (2, 15), (3, 4), (3, 15), (3, 16), (4, 5), (4, 16), (5, 6), (5, 16), (5, 17), (6, 7), (6, 17), (7, 8), (7, 17), (7, 18), (8, 9), (8, 18), (8, 20), (9, 10), (9, 20), (10, 11), (10, 12), (10, 20), (11, 12), (12, 13), (12, 19), (12, 20), (13, 14), (13, 19), (14, 15), (14, 18), (14, 19), (15, 16), (15, 17), (15, 18), (16, 17), (17, 18), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [26, 27, 30], [[26, 27, 30]]⟩,
  ⟨[(1, 2)], 1, [23, 25], [[23, 25, 27]]⟩,
  ⟨[], 1, [24, 46], [[24, 25, 46]]⟩,
  ⟨[], 1, [45, 47], [[45, 46, 47]]⟩,
  ⟨[(1, 4)], 2, [29, 33], [[29, 30, 34], [33, 34, 47]]⟩,
  ⟨[(1, 5)], 1, [38, 39], [[38, 39, 45]]⟩,
  ⟨[(1, 5)], 2, [32, 35], [[35, 36, 39], [32, 33, 36]]⟩,
  ⟨[(5, 6)], 1, [2, 3], [[2, 3, 32]]⟩,
  ⟨[(6, 7)], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(4, 6)], 2, [28], [[28, 29, 31]]⟩,
  ⟨[(5, 6)], 1, [7, 8], [[7, 8, 35]]⟩,
  ⟨[(1, 6)], 2, [9, 42], [[8, 9, 37], [37, 38, 42]]⟩,
  ⟨[(1, 6), (4, 7)], 2, [0, 4], [[4, 5, 7], [0, 3, 5]]⟩,
  ⟨[(4, 7)], 1, [41, 44], [[41, 42, 44]]⟩,
  ⟨[(3, 7)], 2, [20, 21], [[21, 22, 44], [20, 22, 24]]⟩,
  ⟨[(3, 8)], 1, [40, 43], [[40, 41, 43]]⟩,
  ⟨[(1, 9)], 2, [6, 12], [[6, 9, 11], [11, 12, 40]]⟩,
  ⟨[(1, 9)], 1, [16, 17], [[16, 17, 43]]⟩,
  ⟨[(3, 9)], 2, [15, 18], [[15, 17, 19], [18, 19, 21]]⟩,
  ⟨[(1, 9), (3, 10)], 2, [10, 13], [[10, 12, 14], [13, 14, 16]]⟩,
  ⟨[(0, 6), (1, 4), (2, 8), (3, 9), (4, 10), (5, 10), (6, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 273, 529, 4177, 140369, 4498513, 8589934596, 34907217],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [12], [], [11, 12], [], [], [], [5], [], [], [0], [], [0, 1], [], [], [2], [], [2, 3], [], [], [9], [], [], [26], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [18], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 23, 24, 25], [11, 12, 15], [18, 20], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 14], [11, 12, 15, 18, 19, 20], [5, 6], [0, 1, 4, 5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10], [0, 1, 4], [2, 3, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21], [9, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2931


open D2931
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2931
namespace Bench.D3010
namespace D3010
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 16), (1, 2), (1, 12), (2, 3), (2, 12), (2, 15), (3, 4), (3, 15), (4, 5), (4, 15), (4, 18), (5, 6), (5, 18), (6, 7), (6, 17), (6, 18), (6, 19), (7, 8), (7, 19), (8, 9), (8, 19), (8, 20), (9, 10), (9, 20), (10, 11), (10, 16), (10, 20), (11, 16), (12, 13), (12, 14), (12, 15), (12, 16), (13, 14), (13, 16), (13, 17), (13, 19), (13, 20), (14, 15), (14, 17), (14, 18), (15, 18), (16, 20), (17, 18), (17, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 37, 41], [[35, 37, 41]]⟩,
  ⟨[(0, 2)], 1, [31, 32], [[31, 32, 35]]⟩,
  ⟨[], 1, [33, 40], [[32, 33, 40]]⟩,
  ⟨[(0, 3)], 2, [43, 45], [[40, 42, 43], [41, 42, 45]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 45]]⟩,
  ⟨[(1, 5)], 2, [19, 38], [[17, 19, 46], [37, 38, 46]]⟩,
  ⟨[], 1, [39, 47], [[38, 39, 47]]⟩,
  ⟨[(2, 6)], 2, [34, 44], [[31, 34, 36], [36, 39, 44]]⟩,
  ⟨[(5, 6)], 1, [2, 3], [[2, 3, 34]]⟩,
  ⟨[], 1, [30], [[1, 3, 30]]⟩,
  ⟨[(5, 6)], 2, [27, 29], [[27, 28, 30], [28, 29, 44]]⟩,
  ⟨[(2, 7)], 1, [23, 24], [[23, 24, 47]]⟩,
  ⟨[(2, 7)], 2, [22, 25], [[22, 24, 26], [25, 26, 29]]⟩,
  ⟨[(2, 7), (4, 8)], 2, [16, 20], [[20, 21, 23], [16, 19, 21]]⟩,
  ⟨[(0, 8)], 1, [7, 8], [[7, 8, 33]]⟩,
  ⟨[(5, 9)], 2, [0, 4], [[4, 5, 7], [0, 2, 5]]⟩,
  ⟨[(3, 9)], 1, [12, 13], [[12, 13, 43]]⟩,
  ⟨[(5, 10)], 2, [6, 9], [[6, 8, 10], [9, 10, 12]]⟩,
  ⟨[(1, 9), (5, 10)], 2, [11, 14], [[11, 13, 15], [14, 15, 18]]⟩,
  ⟨[(0, 8), (1, 3), (2, 3), (3, 5), (4, 9), (5, 10), (6, 7), (7, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 2147483652, 4294967300, 273, 8, 150097, 8785, 543313, 17910353],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [6], [], [5, 6], [], [], [2], [], [2, 3], [], [], [0], [], [], [0, 1], [], [], [9], [], [8, 9], [], [], [10], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [5, 6, 7], [16], [26], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6, 7, 25], [0, 1, 2, 3, 4, 5, 6, 7, 22, 23, 24, 25], [2, 3, 4, 5, 6, 7, 23, 25], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 22], [20], [8, 9, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3010


open D3010
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3010
namespace Bench.D3141
namespace D3141
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 17), (1, 2), (1, 12), (2, 3), (2, 12), (2, 14), (3, 4), (3, 14), (4, 5), (4, 14), (4, 15), (4, 16), (5, 6), (5, 15), (5, 18), (6, 7), (6, 18), (6, 20), (7, 8), (7, 20), (8, 9), (8, 19), (8, 20), (9, 10), (9, 19), (10, 11), (10, 13), (10, 17), (10, 19), (11, 17), (12, 13), (12, 14), (12, 16), (12, 17), (13, 15), (13, 16), (13, 17), (13, 18), (13, 19), (14, 16), (15, 16), (15, 18), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 35, 38], [[33, 35, 38]]⟩,
  ⟨[], 1, [37, 43], [[37, 38, 43]]⟩,
  ⟨[], 1, [13, 14], [[13, 14, 43]]⟩,
  ⟨[(1, 3)], 2, [12, 34], [[34, 35, 42], [12, 14, 42]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 34]]⟩,
  ⟨[(3, 4)], 2, [6, 9], [[9, 10, 12], [6, 8, 10]]⟩,
  ⟨[(3, 5)], 1, [4, 5], [[4, 5, 7]]⟩,
  ⟨[(0, 6)], 1, [36, 39], [[33, 36, 39]]⟩,
  ⟨[(0, 7)], 2, [0, 3], [[2, 3, 36], [0, 2, 5]]⟩,
  ⟨[], 1, [32], [[1, 3, 32]]⟩,
  ⟨[(0, 6)], 2, [28, 29], [[29, 30, 39], [28, 30, 32]]⟩,
  ⟨[], 1, [31, 41], [[29, 31, 41]]⟩,
  ⟨[(2, 7)], 2, [44, 45], [[37, 40, 44], [40, 41, 45]]⟩,
  ⟨[], 1, [46, 47], [[45, 46, 47]]⟩,
  ⟨[(8, 9)], 1, [19, 20], [[19, 20, 46]]⟩,
  ⟨[(7, 10)], 2, [15, 16], [[15, 17, 19], [16, 17, 44]]⟩,
  ⟨[(1, 9)], 2, [11], [[11, 13, 16]]⟩,
  ⟨[(8, 9)], 1, [24, 25], [[24, 25, 47]]⟩,
  ⟨[(7, 9)], 2, [18, 21], [[21, 22, 25], [18, 20, 22]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [23, 26], [[23, 24, 27], [26, 27, 31]]⟩,
  ⟨[(1, 5), (2, 4), (4, 8), (6, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 614763089, 273, 8785, 16977, 8, 133713, 19171921, 1083985],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [17], [], [17, 19], [], [], [21], [], [20, 21], [], [], [], [5], [], [], [6], [], [], [3], [], [], [2, 3], [], [0], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [17, 19, 22], [17, 19, 20, 21, 22, 23, 24], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 6, 8, 9, 11, 12], [0, 1, 12], [20, 21, 24], [25], [5, 7], [2, 3, 4, 6, 8, 9], [6, 8], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3141


open D3141
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3141
namespace Bench.D3187
namespace D3187
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 14), (1, 18), (1, 19), (2, 3), (2, 19), (3, 4), (3, 15), (3, 19), (4, 5), (4, 15), (5, 6), (5, 12), (5, 15), (6, 7), (6, 12), (6, 16), (7, 8), (7, 16), (8, 9), (8, 16), (8, 17), (9, 10), (9, 17), (10, 11), (10, 17), (10, 20), (11, 18), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 17), (13, 18), (13, 20), (14, 15), (14, 18), (14, 19), (15, 19), (16, 17), (17, 20), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 30], [[1, 2, 30]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 42], [[4, 5, 42]]⟩,
  ⟨[], 1, [37, 39], [[37, 39, 42]]⟩,
  ⟨[(0, 3)], 2, [31, 40], [[39, 40, 47], [30, 31, 47]]⟩,
  ⟨[(3, 4)], 1, [27, 29], [[27, 29, 31]]⟩,
  ⟨[(3, 4)], 2, [28, 38], [[28, 29, 46], [38, 40, 46]]⟩,
  ⟨[(0, 4)], 2, [33, 36], [[32, 33, 37], [32, 36, 38]]⟩,
  ⟨[(2, 5)], 1, [6, 43], [[4, 6, 43]]⟩,
  ⟨[(4, 5)], 2, [34, 44], [[33, 34, 41], [41, 43, 44]]⟩,
  ⟨[(5, 6)], 1, [15, 16], [[15, 16, 34]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 16]]⟩,
  ⟨[(5, 7)], 2, [9, 11], [[9, 10, 13], [10, 11, 44]]⟩,
  ⟨[(2, 8)], 1, [35, 45], [[35, 36, 45]]⟩,
  ⟨[(6, 9)], 2, [14, 19], [[18, 19, 35], [14, 15, 18]]⟩,
  ⟨[(2, 8), (4, 9)], 2, [3, 7], [[3, 6, 8], [7, 8, 11]]⟩,
  ⟨[(6, 9)], 1, [23, 24], [[23, 24, 45]]⟩,
  ⟨[(0, 9)], 2, [22, 25], [[22, 24, 26], [25, 26, 28]]⟩,
  ⟨[(0, 9), (4, 10)], 2, [17, 20], [[20, 21, 23], [17, 19, 21]]⟩,
  ⟨[(0, 1), (1, 8), (2, 6), (3, 7), (4, 5), (5, 6), (6, 9), (7, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37513, 4295004809, 17, 1161, 545417, 17977993, 4, 65, 575820425],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [26], [], [], [5], [], [], [5, 6], [], [10], [], [], [10, 12], [], [8], [], [], [1], [], [0, 1], [], [], [2], [], [2, 3], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [21], [], [5, 6, 10, 11, 12, 13, 14, 15, 16], [10, 12, 13], [7, 8], [0, 1, 4, 7, 8, 9], [5, 6, 10, 11, 12, 13, 14, 15, 16, 17], [0, 1, 4, 7, 8, 9, 18], [5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 24, 25, 26], [0, 1, 2, 3, 4, 7, 8, 9, 18, 19, 20], [5, 6, 11, 15, 16], [25, 26], [16], [5, 6, 11], [0, 1, 4], [2, 3, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3187


open D3187
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3187
namespace Bench.D3246
namespace D3246
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (0, 18), (1, 2), (1, 12), (2, 3), (2, 12), (2, 13), (3, 4), (3, 13), (3, 16), (4, 5), (4, 16), (5, 6), (5, 16), (5, 21), (6, 7), (6, 21), (7, 8), (7, 15), (7, 21), (8, 9), (8, 14), (8, 15), (8, 20), (9, 10), (9, 20), (10, 11), (10, 19), (10, 20), (11, 18), (11, 19), (12, 13), (12, 14), (12, 17), (12, 18), (13, 14), (13, 15), (13, 16), (13, 21), (14, 15), (14, 17), (14, 20), (15, 21), (16, 21), (17, 18), (17, 19), (17, 20), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 31], [[1, 3, 31]]⟩,
  ⟨[(0, 1)], 1, [2, 36], [[2, 3, 36]]⟩,
  ⟨[(0, 2)], 1, [32, 49], [[31, 32, 49]]⟩,
  ⟨[(0, 2)], 2, [35, 47], [[35, 36, 46], [46, 47, 49]]⟩,
  ⟨[], 1, [48, 50], [[47, 48, 50]]⟩,
  ⟨[(0, 3)], 2, [28, 30], [[28, 29, 32], [29, 30, 50]]⟩,
  ⟨[(0, 4)], 1, [42, 43], [[42, 43, 48]]⟩,
  ⟨[(0, 5)], 1, [26, 27], [[26, 27, 30]]⟩,
  ⟨[(0, 5)], 2, [22, 23], [[22, 25, 27], [23, 25, 43]]⟩,
  ⟨[(2, 5), (4, 6)], 2, [34], [[34, 35, 42]]⟩,
  ⟨[(4, 5)], 1, [24, 41], [[23, 24, 41]]⟩,
  ⟨[(4, 5)], 2, [33, 38], [[37, 38, 41], [33, 34, 37]]⟩,
  ⟨[], 1, [40, 44], [[38, 40, 44]]⟩,
  ⟨[(4, 6)], 2, [19, 21], [[20, 21, 44], [19, 20, 24]]⟩,
  ⟨[(5, 7)], 1, [7, 8], [[7, 8, 33]]⟩,
  ⟨[(1, 8)], 2, [0, 4], [[0, 2, 5], [4, 5, 7]]⟩,
  ⟨[(4, 8)], 1, [39, 45], [[39, 40, 45]]⟩,
  ⟨[(1, 9)], 2, [6, 11], [[10, 11, 39], [6, 8, 10]]⟩,
  ⟨[], 1, [9, 13], [[9, 11, 13]]⟩,
  ⟨[(1, 9)], 2, [12, 16], [[12, 13, 15], [15, 16, 45]]⟩,
  ⟨[(5, 9)], 2, [14, 17], [[14, 16, 18], [17, 18, 21]]⟩,
  ⟨[(0, 7), (1, 4), (2, 8), (3, 4), (4, 5), (5, 9), (6, 10), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 273, 9065041, 1200721, 2129, 34359738372, 8, 608850513, 34230865, 70225],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [8], [], [8, 9], [], [], [6], [], [], [4], [], [2, 4], [], [], [0], [], [], [0, 1], [], [], [12], [], [], [18], [], [], [18, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [22], [8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [], [28], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 16], [0, 1, 2, 3, 4, 5, 6, 7, 11, 13], [5, 6], [2, 3, 4, 5, 6, 7], [12, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [19], [0, 1, 11], [2, 3, 4], [25, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28], [18, 20, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3246


open D3246
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3246
namespace Bench.D3247
namespace D3247
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 15), (1, 16), (1, 20), (2, 3), (2, 15), (3, 4), (3, 15), (3, 19), (4, 5), (4, 19), (5, 6), (5, 18), (5, 19), (6, 7), (6, 13), (6, 18), (7, 8), (7, 12), (7, 13), (8, 9), (8, 12), (8, 17), (9, 10), (9, 17), (9, 21), (10, 11), (10, 21), (11, 20), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 18), (14, 15), (14, 18), (14, 19), (15, 16), (15, 19), (16, 17), (16, 20), (17, 20), (17, 21), (18, 19), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[], 1, [5, 46], [[5, 6, 46]]⟩,
  ⟨[(0, 3)], 1, [32, 50], [[31, 32, 50]]⟩,
  ⟨[(0, 3)], 2, [45, 48], [[45, 46, 47], [47, 48, 50]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 48]]⟩,
  ⟨[(3, 5)], 1, [36, 37], [[36, 37, 45]]⟩,
  ⟨[(4, 5)], 2, [23, 24], [[24, 25, 37], [23, 25, 27]]⟩,
  ⟨[(0, 5), (3, 6)], 2, [26, 29], [[29, 30, 32], [26, 28, 30]]⟩,
  ⟨[(2, 5), (4, 6)], 2, [4, 35], [[35, 36, 43], [4, 5, 43]]⟩,
  ⟨[], 1, [34, 40], [[34, 35, 40]]⟩,
  ⟨[(6, 7)], 1, [33, 38], [[33, 34, 38]]⟩,
  ⟨[], 1, [39, 41], [[38, 39, 41]]⟩,
  ⟨[(6, 8)], 2, [44, 49], [[41, 42, 49], [40, 42, 44]]⟩,
  ⟨[(7, 9)], 1, [21, 22], [[21, 22, 33]]⟩,
  ⟨[(6, 9)], 2, [17, 19], [[17, 18, 22], [18, 19, 39]]⟩,
  ⟨[(3, 9), (6, 10)], 2, [20], [[20, 21, 24]]⟩,
  ⟨[(8, 9)], 1, [10, 11], [[10, 11, 44]]⟩,
  ⟨[(5, 10)], 2, [3, 7], [[7, 8, 10], [3, 4, 8]]⟩,
  ⟨[(6, 9), (7, 10)], 2, [14, 16], [[15, 16, 49], [14, 15, 19]]⟩,
  ⟨[(5, 9)], 2, [9, 12], [[9, 11, 13], [12, 13, 16]]⟩,
  ⟨[(0, 1), (1, 6), (2, 7), (3, 9), (4, 10), (6, 9), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2249353, 283273, 17182118537, 17, 33, 34755209, 37513, 2185, 4, 278024841],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [28], [], [5], [], [4, 5], [], [], [0], [], [], [0, 1], [], [], [3], [], [], [8], [], [7], [], [], [21], [], [], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [18, 19], [8, 10], [], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [7, 20], [8, 10, 14], [3, 9], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14], [3, 8, 9, 10, 13, 14], [0, 1, 2, 3, 8, 9, 10, 11, 13, 14], [17], [4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22], [27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 24, 27, 28], [21, 23], [0, 1, 2], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 27, 28]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3247


open D3247
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3247
namespace Bench.D3249
namespace D3249
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 13), (0, 15), (1, 2), (1, 13), (2, 3), (2, 13), (2, 17), (3, 4), (3, 17), (3, 21), (4, 5), (4, 20), (4, 21), (5, 6), (5, 18), (5, 20), (6, 7), (6, 18), (7, 8), (7, 12), (7, 18), (8, 9), (8, 12), (8, 14), (9, 10), (9, 14), (9, 16), (10, 11), (10, 16), (11, 15), (11, 16), (12, 13), (12, 14), (12, 17), (12, 18), (12, 19), (13, 14), (13, 15), (13, 17), (14, 15), (14, 16), (15, 16), (17, 19), (17, 21), (18, 19), (18, 20), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 31], [[1, 3, 31]]⟩,
  ⟨[(0, 1)], 1, [2, 39], [[2, 3, 39]]⟩,
  ⟨[], 1, [38, 41], [[38, 39, 41]]⟩,
  ⟨[(0, 2)], 2, [32, 42], [[41, 42, 43], [31, 32, 43]]⟩,
  ⟨[(0, 3)], 1, [33, 34], [[33, 34, 38]]⟩,
  ⟨[(3, 4)], 1, [35, 40], [[33, 35, 40]]⟩,
  ⟨[(4, 5)], 1, [37, 44], [[35, 37, 44]]⟩,
  ⟨[], 1, [45, 49], [[44, 45, 49]]⟩,
  ⟨[(4, 7)], 1, [7, 8], [[7, 8, 40]]⟩,
  ⟨[(6, 7)], 2, [6, 11], [[6, 8, 10], [10, 11, 45]]⟩,
  ⟨[(0, 8)], 1, [27, 28], [[27, 28, 42]]⟩,
  ⟨[(2, 8)], 2, [26, 29], [[26, 28, 30], [29, 30, 32]]⟩,
  ⟨[(2, 8), (3, 9)], 2, [23, 24], [[24, 25, 34], [23, 25, 27]]⟩,
  ⟨[(5, 9)], 1, [36, 46], [[36, 37, 46]]⟩,
  ⟨[(4, 9)], 2, [47, 50], [[48, 49, 50], [46, 47, 48]]⟩,
  ⟨[(0, 9)], 2, [9, 13], [[9, 11, 14], [13, 14, 50]]⟩,
  ⟨[(4, 9), (5, 10)], 2, [20, 22], [[21, 22, 36], [20, 21, 24]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [12, 16], [[16, 17, 47], [12, 13, 17]]⟩,
  ⟨[(5, 9)], 2, [15, 18], [[15, 16, 19], [18, 19, 22]]⟩,
  ⟨[(1, 9), (6, 10)], 2, [0, 4], [[0, 2, 5], [4, 5, 7]]⟩,
  ⟨[(0, 9), (1, 10), (2, 7), (3, 4), (4, 5), (5, 10), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2396753, 4, 34902609, 8, 278172241, 273, 70225, 137441350225, 8785, 2129],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [0], [], [0, 1], [], [], [18], [], [], [], [8], [], [], [5], [], [2], [], [], [2, 3], [], [7], [], [], [14], [], [], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [15, 16], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 18, 19, 20, 21, 22, 23], [7, 13], [2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 18, 19, 21, 22], [2, 3, 6], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24], [28], [0, 1, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 27, 28], [14, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28], [2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 18, 19, 21], [18, 19], [2, 3, 6, 12], [4, 5], [2, 3, 4, 5, 6, 11, 12], [2, 3, 4, 5, 6, 8, 9, 10, 11, 12], [8, 9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3249


open D3249
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3249
namespace Bench.D3250
namespace D3250
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (0, 15), (1, 2), (1, 12), (1, 13), (2, 3), (2, 13), (3, 4), (3, 13), (3, 17), (4, 5), (4, 17), (5, 6), (5, 17), (5, 18), (6, 7), (6, 18), (6, 19), (7, 8), (7, 14), (7, 19), (7, 20), (8, 9), (8, 20), (8, 21), (9, 10), (9, 21), (10, 11), (10, 15), (10, 21), (11, 15), (12, 13), (12, 14), (12, 15), (12, 20), (12, 21), (13, 14), (13, 16), (13, 17), (14, 16), (14, 19), (14, 20), (15, 21), (16, 17), (16, 18), (16, 19), (17, 18), (18, 19), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 39, 41], [[38, 39, 41]]⟩,
  ⟨[(1, 2)], 1, [40, 45], [[39, 40, 45]]⟩,
  ⟨[(1, 3)], 1, [42, 47], [[41, 42, 47]]⟩,
  ⟨[(1, 3)], 2, [48, 49], [[45, 46, 48], [46, 47, 49]]⟩,
  ⟨[(1, 4)], 1, [21, 22], [[21, 22, 42]]⟩,
  ⟨[(1, 4)], 2, [17, 18], [[17, 19, 22], [18, 19, 49]]⟩,
  ⟨[(0, 5)], 1, [33, 34], [[33, 34, 38]]⟩,
  ⟨[(1, 5)], 2, [23, 36], [[21, 23, 43], [34, 36, 43]]⟩,
  ⟨[(0, 5), (3, 6)], 2, [14, 15], [[14, 16, 18], [15, 16, 48]]⟩,
  ⟨[(0, 6)], 1, [20, 25], [[20, 23, 25]]⟩,
  ⟨[(3, 6)], 2, [26, 37], [[36, 37, 50], [25, 26, 50]]⟩,
  ⟨[], 1, [35, 44], [[35, 37, 44]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 44]]⟩,
  ⟨[(8, 9)], 1, [29, 32], [[29, 30, 32]]⟩,
  ⟨[], 1, [3], [[1, 3, 32]]⟩,
  ⟨[(7, 9)], 2, [2], [[2, 3, 35]]⟩,
  ⟨[(6, 9)], 2, [24, 27], [[24, 26, 28], [27, 28, 31]]⟩,
  ⟨[(1, 8), (6, 9)], 2, [0, 6], [[0, 2, 5], [5, 6, 33]]⟩,
  ⟨[(0, 9)], 1, [12, 13], [[12, 13, 15]]⟩,
  ⟨[(2, 9)], 2, [9, 10], [[10, 11, 40], [9, 11, 13]]⟩,
  ⟨[(0, 9)], 2, [4, 7], [[4, 6, 8], [7, 8, 10]]⟩,
  ⟨[(0, 8), (1, 9), (2, 10), (3, 8), (4, 10), (6, 10), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 65, 2249361, 8, 549755813953, 2193, 70289, 545425, 8540817, 68309649],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [5], [], [], [0], [], [0, 1], [], [], [3], [], [3, 4], [], [], [17], [], [], [], [22], [], [], [16], [], [], [7], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [5, 6], [0, 1, 2, 3, 4, 5, 6, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29], [9], [0, 1, 2, 3, 4, 5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 17, 18, 22, 23, 24, 25, 26, 27, 28, 29], [], [0, 1, 2], [0, 1, 2, 3, 4, 17, 18, 22, 23, 24, 25, 26, 27, 28], [22, 24], [19], [0, 1, 2, 3, 4, 5, 6, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 28], [0, 1, 2, 3, 4, 18, 25, 28], [0, 1, 2, 3, 4, 17, 18, 23, 25, 26, 28], [3, 4, 18], [17, 23], [15, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3250


open D3250
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3250
noncomputable def D2931seed1_0 := weave 18 Bench.D2931.init Bench.D3010.init
noncomputable def D2931seed1_1 := weave 18 Bench.D3141.init Bench.D3187.init
noncomputable def D2931seed1_2 := weave 18 Bench.D3246.init Bench.D3247.init
noncomputable def D2931seed1_3 := weave 18 Bench.D3249.init Bench.D3250.init
noncomputable def D2931seed2_0 := weave 19 D2931seed1_0 D2931seed1_1
noncomputable def D2931seed2_1 := weave 19 D2931seed1_2 D2931seed1_3
noncomputable def D2931seed3_0 := weave 20 D2931seed2_0 D2931seed2_1
theorem D2931v0 : Verified Wide12x3.dims Wide12x3.wires D2931seed3_0 0 D2931seed3_0 := start _ _ _
theorem D2931ck6 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 6 D2931seed3_0 = true := by decide +kernel
theorem D2931v6 : Verified Wide12x3.dims Wide12x3.wires D2931seed3_0 6 (validMask Wide12x3.dims) := chunk_verified (n:=6) Wide12x3.good Wide12x3.perm D2931v0 D2931ck6
theorem D2931split3_0 : Full Wide12x2.dims Wide12x2.wires D2931seed2_0 6 ∧ Full Wide12x2.dims Wide12x2.wires D2931seed2_1 6 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D2931v6
theorem D2931split2_0 : Full Wide12x1.dims Wide12x1.wires D2931seed1_0 6 ∧ Full Wide12x1.dims Wide12x1.wires D2931seed1_1 6 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2931split3_0.1
theorem D2931split2_1 : Full Wide12x1.dims Wide12x1.wires D2931seed1_2 6 ∧ Full Wide12x1.dims Wide12x1.wires D2931seed1_3 6 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2931split3_0.2
theorem D2931split1_0 : Full gs net Bench.D2931.init 6 ∧ Full gs net Bench.D3010.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2931split2_0.1
theorem D2931split1_1 : Full gs net Bench.D3141.init 6 ∧ Full gs net Bench.D3187.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2931split2_0.2
theorem D2931split1_2 : Full gs net Bench.D3246.init 6 ∧ Full gs net Bench.D3247.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2931split2_1.1
theorem D2931split1_3 : Full gs net Bench.D3249.init 6 ∧ Full gs net Bench.D3250.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2931split2_1.2
theorem Bench.D2931.result : Certified Bench.D2931.D2931.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2931.program_ok routing D2931split1_0.1
#print axioms Bench.D2931.result
theorem Bench.D3010.result : Certified Bench.D3010.D3010.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3010.program_ok routing D2931split1_0.2
#print axioms Bench.D3010.result
theorem Bench.D3141.result : Certified Bench.D3141.D3141.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3141.program_ok routing D2931split1_1.1
#print axioms Bench.D3141.result
theorem Bench.D3187.result : Certified Bench.D3187.D3187.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3187.program_ok routing D2931split1_1.2
#print axioms Bench.D3187.result
theorem Bench.D3246.result : Certified Bench.D3246.D3246.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3246.program_ok routing D2931split1_2.1
#print axioms Bench.D3246.result
theorem Bench.D3247.result : Certified Bench.D3247.D3247.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3247.program_ok routing D2931split1_2.2
#print axioms Bench.D3247.result
theorem Bench.D3249.result : Certified Bench.D3249.D3249.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3249.program_ok routing D2931split1_3.1
#print axioms Bench.D3249.result
theorem Bench.D3250.result : Certified Bench.D3250.D3250.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3250.program_ok routing D2931split1_3.2
#print axioms Bench.D3250.result
