import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D5157
namespace D5157
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 16), (1, 2), (1, 12), (2, 3), (2, 12), (2, 13), (3, 4), (3, 13), (3, 15), (4, 5), (4, 15), (4, 19), (5, 6), (5, 19), (6, 7), (6, 19), (6, 20), (7, 8), (7, 20), (8, 9), (8, 18), (8, 20), (9, 10), (9, 14), (9, 18), (10, 11), (10, 14), (10, 16), (11, 16), (12, 13), (12, 14), (12, 16), (13, 14), (13, 15), (14, 15), (14, 16), (14, 17), (14, 18), (15, 17), (15, 19), (17, 18), (17, 19), (17, 20), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [37, 39, 41], [[37, 39, 41]]⟩,
  ⟨[(0, 2)], 1, [35, 36], [[35, 36, 37]]⟩,
  ⟨[], 1, [10, 11], [[10, 11, 36]]⟩,
  ⟨[], 1, [9, 13], [[9, 11, 13]]⟩,
  ⟨[(0, 4)], 2, [14, 44], [[41, 42, 44], [13, 14, 42]]⟩,
  ⟨[(3, 5)], 1, [6, 8], [[6, 8, 10]]⟩,
  ⟨[(2, 5)], 2, [7, 33], [[32, 33, 35], [7, 8, 32]]⟩,
  ⟨[(1, 6)], 1, [40, 43], [[39, 40, 43]]⟩,
  ⟨[(3, 6)], 2, [46, 47], [[43, 45, 46], [44, 45, 47]]⟩,
  ⟨[(1, 7)], 1, [34, 38], [[33, 34, 38]]⟩,
  ⟨[(7, 8)], 1, [2, 3], [[2, 3, 34]]⟩,
  ⟨[], 1, [31], [[1, 3, 31]]⟩,
  ⟨[(7, 8)], 2, [28, 29], [[28, 30, 31], [29, 30, 38]]⟩,
  ⟨[(3, 8)], 2, [25, 27], [[25, 26, 29], [26, 27, 40]]⟩,
  ⟨[(5, 8), (7, 9)], 2, [0, 4], [[0, 2, 5], [4, 5, 7]]⟩,
  ⟨[(6, 8), (7, 9)], 2, [22, 24], [[23, 24, 46], [22, 23, 27]]⟩,
  ⟨[(1, 9)], 1, [18, 19], [[18, 19, 47]]⟩,
  ⟨[(1, 9)], 2, [17, 20], [[20, 21, 24], [17, 19, 21]]⟩,
  ⟨[(1, 9), (4, 10)], 2, [12, 15], [[15, 16, 18], [12, 14, 16]]⟩,
  ⟨[(0, 6), (1, 7), (3, 6), (4, 9), (5, 10), (6, 7), (7, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 273, 72520273, 2129, 8, 549828334161, 9605713, 16977, 561745],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [7], [], [7, 8], [], [], [21], [], [], [24], [], [], [1], [], [0, 1], [], [], [3], [], [], [2, 3], [], [], [6], [], [9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [7, 8, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [14], [0, 1, 2, 3, 4, 5, 6, 10, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27], [21, 25], [0, 1, 2, 3, 4, 5, 6, 10, 16, 17, 18, 22, 23, 24, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [6, 10], [0, 1, 2, 3, 4, 5, 6, 10, 16, 17, 18, 22, 23, 24], [23, 24], [6, 10, 18], [0, 1, 2, 3, 4, 5, 6, 10, 16, 17, 18], [2, 3, 5, 6, 10, 16, 18], [2, 3, 5], [0, 1, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5157


open D5157
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5157
namespace Bench.D5159
namespace D5159
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 12), (1, 17), (2, 3), (2, 12), (3, 4), (3, 12), (3, 13), (4, 5), (4, 13), (5, 6), (5, 13), (5, 14), (6, 7), (6, 14), (6, 18), (7, 8), (7, 18), (8, 9), (8, 18), (8, 19), (9, 10), (9, 16), (9, 19), (9, 20), (10, 11), (10, 20), (11, 17), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (14, 15), (14, 18), (15, 16), (15, 18), (15, 19), (16, 17), (16, 19), (16, 20), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 38], [[33, 34, 38]]⟩,
  ⟨[], 1, [39, 41], [[38, 39, 41]]⟩,
  ⟨[], 1, [42, 47], [[41, 42, 47]]⟩,
  ⟨[(1, 4)], 2, [35, 44], [[40, 42, 44], [34, 35, 40]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 44]]⟩,
  ⟨[(1, 4)], 2, [21, 22], [[21, 23, 26], [22, 23, 47]]⟩,
  ⟨[(1, 5)], 1, [27, 45], [[25, 27, 45]]⟩,
  ⟨[], 1, [43, 46], [[43, 45, 46]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 46]]⟩,
  ⟨[(5, 7)], 2, [24, 28], [[24, 27, 29], [28, 29, 31]]⟩,
  ⟨[(3, 7), (6, 8)], 2, [36], [[35, 36, 43]]⟩,
  ⟨[(5, 7)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(5, 6)], 2, [0, 4], [[0, 2, 5], [4, 5, 36]]⟩,
  ⟨[(1, 7)], 1, [19, 20], [[19, 20, 22]]⟩,
  ⟨[(2, 7)], 2, [16, 17], [[16, 18, 20], [17, 18, 39]]⟩,
  ⟨[], 1, [13, 15], [[13, 15, 17]]⟩,
  ⟨[(0, 8)], 2, [14, 32], [[14, 15, 37], [32, 33, 37]]⟩,
  ⟨[(8, 9)], 1, [11, 12], [[11, 12, 14]]⟩,
  ⟨[(8, 9)], 2, [8, 9], [[8, 10, 12], [9, 10, 32]]⟩,
  ⟨[(1, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 6), (1, 9), (2, 10), (3, 9), (4, 8), (5, 6), (6, 7), (7, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 1097, 35145, 17179869201, 36251977, 4, 272713, 8989001, 136915273],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [11], [], [0], [], [0, 1], [], [], [2], [], [2, 4], [], [], [7], [], [], [8], [], [8, 10], [], [], [], [20], [], [], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [15, 16], [0, 1, 3], [0, 1, 2, 3, 4, 5, 6], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 20, 21, 22, 23, 24, 25, 26, 27], [11, 12], [2, 4, 5], [0, 1, 2, 3, 4, 5, 6, 27], [7, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 20, 21, 22, 23, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 9, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 21, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 20, 21, 22, 23, 24, 25, 26, 27], [20, 22], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [8, 10, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5159


open D5159
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5159
namespace Bench.D5161
namespace D5161
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 14), (1, 18), (2, 3), (2, 13), (2, 14), (3, 4), (3, 13), (4, 5), (4, 12), (4, 13), (5, 6), (5, 12), (6, 7), (6, 12), (6, 17), (7, 8), (7, 17), (8, 9), (8, 17), (8, 20), (9, 10), (9, 20), (10, 11), (10, 19), (10, 20), (11, 15), (11, 18), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (14, 15), (14, 18), (15, 16), (15, 18), (15, 19), (16, 17), (16, 19), (16, 20), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 30], [[1, 2, 30]]⟩,
  ⟨[], 1, [29, 41], [[29, 30, 41]]⟩,
  ⟨[(0, 2)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 2, [4, 38], [[38, 39, 41], [4, 5, 39]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 38]]⟩,
  ⟨[(3, 4)], 1, [32, 37], [[32, 33, 37]]⟩,
  ⟨[(2, 4)], 2, [3, 7], [[3, 4, 8], [7, 8, 37]]⟩,
  ⟨[(3, 5)], 1, [35, 40], [[34, 35, 40]]⟩,
  ⟨[(1, 5)], 2, [31, 44], [[40, 42, 44], [29, 31, 42]]⟩,
  ⟨[], 1, [45, 47], [[44, 45, 47]]⟩,
  ⟨[(1, 7)], 2, [36, 46], [[43, 45, 46], [35, 36, 43]]⟩,
  ⟨[(2, 7)], 1, [12, 13], [[12, 13, 32]]⟩,
  ⟨[(3, 7)], 2, [6, 9], [[9, 10, 13], [6, 7, 10]]⟩,
  ⟨[(1, 7), (5, 8)], 2, [26, 28], [[27, 28, 47], [26, 27, 31]]⟩,
  ⟨[(6, 8)], 1, [17, 18], [[17, 18, 36]]⟩,
  ⟨[(3, 9)], 2, [11, 14], [[14, 15, 17], [11, 12, 15]]⟩,
  ⟨[(3, 9)], 1, [16, 20], [[16, 18, 20]]⟩,
  ⟨[(2, 9)], 2, [19, 23], [[22, 23, 46], [19, 20, 22]]⟩,
  ⟨[(6, 9)], 2, [21, 24], [[21, 23, 25], [24, 25, 28]]⟩,
  ⟨[(1, 4), (2, 4), (3, 5), (4, 8), (6, 8), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 137, 17, 623462985, 34359743049, 281161, 4, 153700937, 8997449],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [25], [], [], [19], [], [11], [], [], [10, 11], [], [6], [], [5, 6], [], [], [4], [], [3, 4], [], [], [0], [], [], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [9], [10, 11, 12], [10, 11, 12, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18], [], [5, 6, 7], [19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [9, 17], [5, 6, 7, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15], [2, 3, 4, 5, 6, 7, 13, 14], [2, 3, 4], [0, 1, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5161


open D5161
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5161
namespace Bench.D5162
namespace D5162
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (0, 15), (0, 18), (0, 20), (1, 2), (1, 20), (2, 3), (2, 19), (2, 20), (3, 4), (3, 19), (4, 5), (4, 17), (4, 19), (5, 6), (5, 17), (6, 7), (6, 12), (6, 17), (7, 8), (7, 12), (8, 9), (8, 12), (8, 16), (9, 10), (9, 16), (10, 11), (10, 16), (10, 18), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 15), (13, 20), (14, 17), (14, 19), (14, 20), (15, 16), (15, 18), (16, 18), (17, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [32, 33, 37], [[32, 33, 37]]⟩,
  ⟨[], 1, [39, 42], [[37, 39, 42]]⟩,
  ⟨[(0, 3)], 1, [34, 38], [[32, 34, 38]]⟩,
  ⟨[(2, 3)], 2, [3, 5], [[2, 5, 39], [2, 3, 38]]⟩,
  ⟨[(2, 4)], 1, [35, 43], [[34, 35, 43]]⟩,
  ⟨[(3, 4)], 2, [4, 45], [[43, 44, 45], [3, 4, 44]]⟩,
  ⟨[(4, 5)], 1, [31], [[1, 4, 31]]⟩,
  ⟨[], 2, [28, 29], [[29, 30, 45], [28, 30, 31]]⟩,
  ⟨[(1, 5)], 1, [36, 40], [[33, 36, 40]]⟩,
  ⟨[(0, 5)], 2, [46, 47], [[40, 41, 46], [41, 42, 47]]⟩,
  ⟨[(3, 6)], 1, [24, 25], [[24, 25, 35]]⟩,
  ⟨[(1, 6)], 2, [23, 26], [[26, 27, 29], [23, 25, 27]]⟩,
  ⟨[(3, 7)], 1, [9, 10], [[9, 10, 47]]⟩,
  ⟨[(7, 8)], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(5, 8)], 2, [11, 14], [[11, 12, 15], [14, 15, 46]]⟩,
  ⟨[(2, 8), (7, 9)], 2, [0, 6], [[0, 5, 7], [6, 7, 10]]⟩,
  ⟨[(0, 9)], 1, [19, 20], [[19, 20, 36]]⟩,
  ⟨[(1, 10)], 2, [18, 21], [[18, 19, 22], [21, 22, 24]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [13, 16], [[13, 14, 17], [16, 17, 20]]⟩,
  ⟨[(0, 8), (1, 8), (2, 5), (3, 5), (4, 9), (5, 10), (6, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[600385, 4, 8590534977, 8, 35989825, 18753, 16, 577, 32],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [], [5], [], [], [5, 6], [], [9], [], [], [7, 9], [], [0], [], [], [0, 1], [], [2], [], [2, 3], [], [], [12], [], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 23, 26, 27], [], [0, 1, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 23, 24, 25, 26, 27], [2, 3, 13], [0, 1, 4], [0, 1, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 23, 26], [24], [23], [0, 1, 4, 16], [0, 1, 4, 7, 8, 9, 14, 16], [0, 1, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 22, 23, 24, 25, 26, 27], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27], [7, 8, 9], [5, 6, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5162


open D5162
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5162
namespace Bench.D5163
namespace D5163
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (0, 20), (1, 2), (1, 18), (2, 3), (2, 17), (2, 18), (3, 4), (3, 17), (4, 5), (4, 16), (4, 17), (5, 6), (5, 16), (6, 7), (6, 14), (6, 16), (7, 8), (7, 13), (7, 14), (8, 9), (8, 13), (8, 19), (9, 10), (9, 15), (9, 19), (10, 11), (10, 15), (10, 20), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (12, 20), (13, 14), (13, 19), (14, 16), (15, 19), (15, 20), (16, 17), (17, 18), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [29, 30, 44], [[29, 30, 44]]⟩,
  ⟨[], 1, [34, 39], [[34, 39, 44]]⟩,
  ⟨[(0, 3)], 1, [25, 26], [[25, 26, 29]]⟩,
  ⟨[(2, 3)], 2, [27, 38], [[26, 27, 43], [34, 38, 43]]⟩,
  ⟨[], 1, [32, 41], [[32, 38, 41]]⟩,
  ⟨[(3, 4)], 2, [22, 23], [[22, 24, 27], [23, 24, 41]]⟩,
  ⟨[], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[(3, 5)], 2, [21, 33], [[32, 33, 40], [20, 21, 40]]⟩,
  ⟨[(0, 6)], 1, [37, 47], [[37, 39, 47]]⟩,
  ⟨[(6, 7)], 1, [36, 46], [[36, 37, 46]]⟩,
  ⟨[(0, 8)], 2, [42, 45], [[33, 35, 42], [35, 36, 45]]⟩,
  ⟨[(5, 8)], 2, [16, 18], [[17, 18, 42], [16, 17, 21]]⟩,
  ⟨[(6, 8)], 1, [2, 3], [[2, 3, 47]]⟩,
  ⟨[], 1, [31], [[1, 3, 31]]⟩,
  ⟨[(1, 8)], 2, [28], [[28, 30, 31]]⟩,
  ⟨[(5, 8)], 1, [12, 13], [[12, 13, 45]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 13]]⟩,
  ⟨[(0, 9)], 2, [6, 8], [[6, 7, 10], [7, 8, 46]]⟩,
  ⟨[(1, 9)], 2, [0, 4], [[4, 5, 8], [0, 2, 5]]⟩,
  ⟨[(6, 9), (8, 10)], 2, [11, 14], [[11, 12, 15], [14, 15, 18]]⟩,
  ⟨[(0, 6), (1, 8), (2, 8), (3, 6), (4, 9), (5, 10), (6, 7), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4296100433, 1133137, 150097, 71912017, 4689, 145, 4, 17386065, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [3], [], [], [2, 3], [], [4], [], [], [4, 6], [], [0], [], [], [0, 1], [], [], [12], [], [19], [], [], [], [20], [], [25], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [12, 17, 18], [19, 20, 21, 22, 23, 24], [0, 1, 11, 12, 13, 17, 18], [0, 1, 4, 6, 7, 11, 12, 13, 14, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 17, 18], [19, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18], [12, 18], [19, 21], [0, 1, 11], [20, 23], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26], [4, 6, 7], [2, 3, 5], [10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5163


open D5163
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5163
namespace Bench.D5475
namespace D5475
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 17), (1, 18), (2, 3), (2, 18), (3, 4), (3, 18), (3, 19), (4, 5), (4, 19), (5, 6), (5, 12), (5, 13), (5, 19), (6, 7), (6, 13), (7, 8), (7, 13), (7, 14), (8, 9), (8, 14), (8, 15), (9, 10), (9, 15), (9, 16), (9, 20), (10, 11), (10, 20), (11, 17), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (14, 15), (15, 16), (16, 17), (16, 20), (17, 18), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [26, 27, 42], [[26, 27, 42]]⟩,
  ⟨[(1, 2)], 1, [28, 44], [[27, 28, 44]]⟩,
  ⟨[(1, 3)], 1, [35, 36], [[35, 36, 42]]⟩,
  ⟨[(1, 3)], 2, [37, 46], [[36, 37, 43], [43, 44, 46]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 46]]⟩,
  ⟨[(2, 4)], 2, [25, 29], [[29, 30, 32], [25, 28, 30]]⟩,
  ⟨[(0, 5)], 1, [22, 24], [[22, 24, 26]]⟩,
  ⟨[(1, 5)], 2, [23, 34], [[23, 24, 41], [34, 35, 41]]⟩,
  ⟨[(5, 6)], 1, [19, 21], [[19, 21, 23]]⟩,
  ⟨[(5, 6)], 2, [20, 33], [[33, 34, 40], [20, 21, 40]]⟩,
  ⟨[(6, 7)], 1, [17, 18], [[17, 18, 20]]⟩,
  ⟨[(6, 7)], 2, [13, 14], [[13, 15, 18], [14, 15, 33]]⟩,
  ⟨[], 1, [16, 39], [[14, 16, 39]]⟩,
  ⟨[(3, 8)], 2, [45, 47], [[38, 39, 47], [37, 38, 45]]⟩,
  ⟨[(2, 9)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[], 2, [0, 5], [[4, 5, 45], [0, 2, 4]]⟩,
  ⟨[], 1, [3, 7], [[3, 5, 7]]⟩,
  ⟨[(2, 9)], 2, [6, 10], [[6, 7, 9], [9, 10, 47]]⟩,
  ⟨[(3, 9)], 2, [8, 11], [[11, 12, 16], [8, 10, 12]]⟩,
  ⟨[(0, 8), (1, 2), (2, 3), (3, 9), (4, 10), (5, 7), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 35145, 2238793, 17443145, 139077961, 4, 33, 1097, 273295689],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [6], [], [], [4], [], [2, 4], [], [], [1], [], [], [], [0, 1], [], [11], [], [11, 13], [], [], [16], [], [], [19], [], [], [], [21], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [20, 21], [12], [11, 12, 13, 14, 15], [11, 12, 13, 14, 15, 16, 17, 18], [11, 12, 13, 14, 15, 16, 17, 18, 19, 25, 27], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10], [0, 1, 2, 3, 4, 8, 10], [0, 1, 10], [11, 13, 15], [16, 17], [19, 27], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 25, 27], [26], [5, 6], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 25, 26, 27], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5475


open D5475
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5475
namespace Bench.D5481
namespace D5481
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 16), (3, 4), (3, 12), (3, 16), (4, 5), (4, 12), (5, 6), (5, 12), (5, 17), (6, 7), (6, 17), (7, 8), (7, 17), (7, 20), (8, 9), (8, 20), (9, 10), (9, 19), (9, 20), (10, 11), (10, 13), (10, 14), (10, 19), (11, 14), (11, 15), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 17), (13, 19), (14, 15), (15, 16), (15, 18), (16, 18), (17, 19), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [30, 31, 41], [[30, 31, 41]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 41]]⟩,
  ⟨[(2, 3)], 1, [33, 38], [[33, 34, 38]]⟩,
  ⟨[(0, 3)], 2, [26, 27], [[26, 28, 30], [27, 28, 38]]⟩,
  ⟨[], 1, [29, 40], [[27, 29, 40]]⟩,
  ⟨[(0, 4)], 2, [37, 45], [[39, 40, 45], [33, 37, 39]]⟩,
  ⟨[(2, 5)], 1, [36, 42], [[35, 36, 42]]⟩,
  ⟨[(1, 5)], 2, [32, 44], [[42, 43, 44], [31, 32, 43]]⟩,
  ⟨[(5, 6)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[], 2, [0, 4], [[0, 2, 5], [4, 5, 44]]⟩,
  ⟨[(2, 6)], 1, [46, 47], [[45, 46, 47]]⟩,
  ⟨[(0, 6)], 2, [23, 25], [[24, 25, 47], [23, 24, 29]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 25]]⟩,
  ⟨[(0, 7)], 2, [18, 19], [[19, 20, 46], [18, 20, 22]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 19]]⟩,
  ⟨[(4, 8)], 2, [13, 14], [[14, 15, 37], [13, 15, 17]]⟩,
  ⟨[], 1, [11, 12], [[11, 12, 14]]⟩,
  ⟨[(1, 9)], 2, [8, 10], [[8, 9, 12], [9, 10, 36]]⟩,
  ⟨[(2, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(0, 5), (1, 9), (2, 10), (3, 10), (4, 9), (5, 8), (6, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 145041737, 279259465, 2225416521, 17, 35145, 4, 19212617, 1124681],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [14], [], [0], [], [], [0, 1], [], [2], [], [2, 4], [], [], [6], [], [6, 7], [], [], [9], [], [], [9, 10], [], [], [], [12], [23], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 21, 22], [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 21, 22, 24, 25], [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 3], [2, 4, 5], [24], [6, 7, 8, 9, 10, 11, 12, 13, 20, 22], [12, 22], [23, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [14, 15], [6, 7, 8, 9, 10, 11, 13], [6, 7, 8], [9, 10, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5481


open D5481
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5481
namespace Bench.D5486
namespace D5486
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (0, 15), (1, 2), (1, 15), (1, 16), (2, 3), (2, 16), (3, 4), (3, 12), (3, 16), (3, 20), (4, 5), (4, 20), (5, 6), (5, 19), (5, 20), (6, 7), (6, 18), (6, 19), (7, 8), (7, 18), (8, 9), (8, 14), (8, 17), (8, 18), (9, 10), (9, 17), (10, 11), (10, 13), (10, 17), (11, 13), (12, 13), (12, 14), (12, 15), (12, 16), (12, 18), (12, 19), (12, 20), (13, 14), (13, 15), (13, 17), (14, 17), (14, 18), (15, 16), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 35, 41], [[33, 35, 41]]⟩,
  ⟨[(1, 2)], 1, [36, 45], [[35, 36, 45]]⟩,
  ⟨[], 1, [5, 6], [[5, 6, 45]]⟩,
  ⟨[(1, 4)], 2, [0, 2], [[0, 3, 5], [2, 3, 41]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 32]]⟩,
  ⟨[], 1, [31, 42], [[30, 31, 42]]⟩,
  ⟨[(0, 5)], 2, [34, 43], [[33, 34, 40], [40, 42, 43]]⟩,
  ⟨[(5, 6)], 1, [37, 44], [[34, 37, 44]]⟩,
  ⟨[(6, 7)], 1, [38, 46], [[37, 38, 46]]⟩,
  ⟨[(7, 8)], 1, [39, 47], [[38, 39, 47]]⟩,
  ⟨[(2, 9)], 2, [11, 12], [[10, 11, 36], [10, 12, 39]]⟩,
  ⟨[(0, 9)], 1, [27, 28], [[27, 28, 31]]⟩,
  ⟨[(5, 9)], 2, [23, 24], [[24, 25, 43], [23, 25, 28]]⟩,
  ⟨[(6, 9)], 2, [26], [[24, 26, 44]]⟩,
  ⟨[(1, 9)], 2, [4, 7], [[7, 8, 11], [4, 6, 8]]⟩,
  ⟨[(7, 9)], 1, [19, 20], [[19, 20, 46]]⟩,
  ⟨[(2, 9)], 2, [15, 17], [[15, 16, 20], [16, 17, 47]]⟩,
  ⟨[(0, 9)], 2, [9, 13], [[9, 12, 14], [13, 14, 17]]⟩,
  ⟨[(1, 9), (2, 10)], 2, [18, 21], [[18, 19, 22], [21, 22, 26]]⟩,
  ⟨[(0, 3), (1, 8), (2, 7), (3, 8), (4, 7), (5, 8), (6, 9), (7, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1169, 4, 19178129, 8, 65, 35955345, 565905, 74385, 4241],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [23], [], [], [8], [], [], [7, 8], [], [], [2], [], [], [2, 3], [], [], [4], [], [0], [], [], [], [0, 1], [], [11], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27], [7, 8, 13, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 9, 14, 15, 16, 17], [7, 8, 13, 23, 25, 26], [7, 8, 13], [2, 3, 4, 5, 6, 14, 15, 16], [2, 3, 5, 14, 15], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 23, 24, 25, 26, 27], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 23, 24, 25, 26, 27], [10], [0, 1, 9], [23, 25], [4, 6], [2, 3, 5]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5486


open D5486
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5486
noncomputable def D5157seed1_0 := weave 18 Bench.D5157.init Bench.D5159.init
noncomputable def D5157seed1_1 := weave 18 Bench.D5161.init Bench.D5162.init
noncomputable def D5157seed1_2 := weave 18 Bench.D5163.init Bench.D5475.init
noncomputable def D5157seed1_3 := weave 18 Bench.D5481.init Bench.D5486.init
noncomputable def D5157seed2_0 := weave 19 D5157seed1_0 D5157seed1_1
noncomputable def D5157seed2_1 := weave 19 D5157seed1_2 D5157seed1_3
noncomputable def D5157seed3_0 := weave 20 D5157seed2_0 D5157seed2_1
theorem D5157v0 : Verified Wide12x3.dims Wide12x3.wires D5157seed3_0 0 D5157seed3_0 := start _ _ _
theorem D5157ck7 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 7 D5157seed3_0 = true := by decide +kernel
theorem D5157v7 : Verified Wide12x3.dims Wide12x3.wires D5157seed3_0 7 (validMask Wide12x3.dims) := chunk_verified (n:=7) Wide12x3.good Wide12x3.perm D5157v0 D5157ck7
theorem D5157split3_0 : Full Wide12x2.dims Wide12x2.wires D5157seed2_0 7 ∧ Full Wide12x2.dims Wide12x2.wires D5157seed2_1 7 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D5157v7
theorem D5157split2_0 : Full Wide12x1.dims Wide12x1.wires D5157seed1_0 7 ∧ Full Wide12x1.dims Wide12x1.wires D5157seed1_1 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D5157split3_0.1
theorem D5157split2_1 : Full Wide12x1.dims Wide12x1.wires D5157seed1_2 7 ∧ Full Wide12x1.dims Wide12x1.wires D5157seed1_3 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D5157split3_0.2
theorem D5157split1_0 : Full gs net Bench.D5157.init 7 ∧ Full gs net Bench.D5159.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5157split2_0.1
theorem D5157split1_1 : Full gs net Bench.D5161.init 7 ∧ Full gs net Bench.D5162.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5157split2_0.2
theorem D5157split1_2 : Full gs net Bench.D5163.init 7 ∧ Full gs net Bench.D5475.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5157split2_1.1
theorem D5157split1_3 : Full gs net Bench.D5481.init 7 ∧ Full gs net Bench.D5486.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5157split2_1.2
theorem Bench.D5157.result : Certified Bench.D5157.D5157.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5157.program_ok routing D5157split1_0.1
#print axioms Bench.D5157.result
theorem Bench.D5159.result : Certified Bench.D5159.D5159.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5159.program_ok routing D5157split1_0.2
#print axioms Bench.D5159.result
theorem Bench.D5161.result : Certified Bench.D5161.D5161.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5161.program_ok routing D5157split1_1.1
#print axioms Bench.D5161.result
theorem Bench.D5162.result : Certified Bench.D5162.D5162.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5162.program_ok routing D5157split1_1.2
#print axioms Bench.D5162.result
theorem Bench.D5163.result : Certified Bench.D5163.D5163.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5163.program_ok routing D5157split1_2.1
#print axioms Bench.D5163.result
theorem Bench.D5475.result : Certified Bench.D5475.D5475.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5475.program_ok routing D5157split1_2.2
#print axioms Bench.D5475.result
theorem Bench.D5481.result : Certified Bench.D5481.D5481.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5481.program_ok routing D5157split1_3.1
#print axioms Bench.D5481.result
theorem Bench.D5486.result : Certified Bench.D5486.D5486.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5486.program_ok routing D5157split1_3.2
#print axioms Bench.D5486.result
