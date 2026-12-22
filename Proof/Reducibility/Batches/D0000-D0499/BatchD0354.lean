import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0354
namespace D0354
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 12), (1, 18), (1, 19), (2, 3), (2, 18), (2, 20), (3, 4), (3, 20), (4, 5), (4, 13), (4, 15), (4, 20), (5, 6), (5, 15), (6, 7), (6, 15), (6, 16), (7, 8), (7, 16), (8, 9), (8, 14), (8, 16), (9, 10), (9, 14), (9, 17), (10, 11), (10, 17), (11, 17), (11, 19), (12, 13), (12, 17), (12, 18), (12, 19), (13, 14), (13, 15), (13, 17), (13, 18), (13, 20), (14, 15), (14, 16), (14, 17), (15, 16), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [37, 39, 44], [[37, 39, 44]]⟩,
  ⟨[(1, 2)], 1, [33, 34], [[33, 34, 39]]⟩,
  ⟨[(1, 3)], 1, [27, 28], [[27, 28, 44]]⟩,
  ⟨[(1, 4)], 1, [36, 46], [[34, 36, 46]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 46]]⟩,
  ⟨[(1, 6)], 2, [26, 29], [[29, 30, 31], [26, 28, 30]]⟩,
  ⟨[(4, 6)], 1, [4, 6], [[4, 6, 36]]⟩,
  ⟨[(2, 7)], 2, [5, 40], [[4, 5, 35], [33, 35, 40]]⟩,
  ⟨[(1, 7)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(2, 6)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(3, 6)], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[], 1, [25, 43], [[24, 25, 43]]⟩,
  ⟨[(0, 7)], 2, [38, 45], [[42, 43, 45], [37, 38, 42]]⟩,
  ⟨[(1, 8)], 1, [41, 47], [[40, 41, 47]]⟩,
  ⟨[(2, 8)], 2, [3, 9], [[3, 5, 8], [8, 9, 47]]⟩,
  ⟨[(2, 8), (7, 9)], 2, [14, 15], [[13, 14, 38], [13, 15, 41]]⟩,
  ⟨[(7, 8)], 2, [7, 10], [[10, 11, 15], [7, 9, 11]]⟩,
  ⟨[(1, 9)], 1, [19, 20], [[19, 20, 45]]⟩,
  ⟨[(0, 9)], 2, [18, 21], [[21, 22, 25], [18, 20, 22]]⟩,
  ⟨[(0, 9), (7, 10)], 2, [12, 16], [[16, 17, 19], [12, 14, 17]]⟩,
  ⟨[(0, 3), (1, 2), (2, 8), (3, 8), (4, 9), (5, 10), (6, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 9353, 19207305, 17545, 1119369, 279254153, 33, 4, 521],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [16], [], [9], [], [], [6], [], [], [], [5, 6], [], [1], [], [0, 1], [], [], [3], [], [], [2, 3], [], [15], [], [], [22], [21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6, 8, 9, 10, 11, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 25, 26, 27], [18], [16, 20], [0, 1, 2, 3, 4, 7, 12, 13, 14], [7], [0, 1, 2, 3, 4, 7, 12, 13, 14, 15, 25, 27], [5, 6, 8, 9, 10, 11], [5, 6, 8], [0, 1, 2, 3, 4, 12, 14], [2, 3, 14], [15, 25], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 24, 25, 26, 27], [9, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0354


open D0354
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0354
namespace Bench.D0358
namespace D0358
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 13), (1, 17), (2, 3), (2, 13), (2, 18), (3, 4), (3, 18), (4, 5), (4, 18), (4, 19), (5, 6), (5, 19), (6, 7), (6, 12), (6, 19), (7, 8), (7, 12), (7, 14), (7, 20), (8, 9), (8, 20), (9, 10), (9, 15), (9, 16), (9, 20), (10, 11), (10, 15), (11, 15), (11, 17), (12, 14), (12, 18), (12, 19), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (14, 16), (14, 18), (14, 20), (15, 16), (15, 17), (16, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [27, 28, 46], [[27, 28, 46]]⟩,
  ⟨[(0, 2)], 1, [26, 44], [[26, 27, 44]]⟩,
  ⟨[], 1, [37, 38], [[37, 38, 44]]⟩,
  ⟨[(0, 3)], 2, [36, 43], [[36, 38, 41], [41, 43, 46]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 43]]⟩,
  ⟨[(1, 4)], 2, [19, 23], [[19, 22, 24], [23, 24, 28]]⟩,
  ⟨[(3, 5)], 1, [40, 42], [[36, 40, 42]]⟩,
  ⟨[(1, 5)], 2, [20, 34], [[20, 21, 33], [33, 34, 42]]⟩,
  ⟨[(2, 6)], 1, [25, 30], [[25, 26, 30]]⟩,
  ⟨[], 1, [29, 31], [[29, 30, 31]]⟩,
  ⟨[(0, 7)], 2, [32, 39], [[31, 32, 45], [37, 39, 45]]⟩,
  ⟨[(7, 8)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[], 2, [0, 4], [[0, 2, 5], [4, 5, 39]]⟩,
  ⟨[(1, 7)], 2, [3, 8], [[3, 4, 7], [7, 8, 40]]⟩,
  ⟨[(2, 8)], 1, [35, 47], [[34, 35, 47]]⟩,
  ⟨[(5, 9)], 2, [16, 18], [[16, 17, 20], [17, 18, 35]]⟩,
  ⟨[(2, 9)], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[(5, 9)], 2, [9, 13], [[12, 13, 47], [9, 10, 12]]⟩,
  ⟨[(2, 9)], 2, [11, 14], [[11, 13, 15], [14, 15, 18]]⟩,
  ⟨[(0, 1), (1, 7), (2, 5), (3, 5), (4, 9), (5, 10), (6, 8), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[150089, 17, 2181705, 76106313, 143215177, 4, 265, 8777, 4278857],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [10], [], [8], [], [], [4], [], [3, 4], [], [], [0], [], [], [0, 1], [], [5], [], [], [], [20], [], [], [], [20, 21], [], [16], [15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 17], [0, 1, 2, 3, 4, 6, 7], [0, 1, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 18, 19, 20, 21, 22, 23, 24, 27], [10, 11], [8, 9], [20, 21, 22, 24, 27], [0, 1, 2, 3, 4, 5, 6, 7, 17, 18], [22], [26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [20, 21, 27], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0358


open D0358
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0358
namespace Bench.D0360
namespace D0360
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 16), (1, 17), (1, 20), (2, 3), (2, 16), (3, 4), (3, 14), (3, 16), (4, 5), (4, 12), (4, 14), (5, 6), (5, 12), (6, 7), (6, 12), (6, 18), (7, 8), (7, 18), (8, 9), (8, 13), (8, 18), (9, 10), (9, 13), (9, 15), (9, 19), (10, 11), (10, 19), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 18), (13, 15), (13, 18), (14, 15), (14, 16), (15, 16), (15, 17), (15, 19), (16, 17), (17, 19), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [42, 43, 45], [[42, 43, 45]]⟩,
  ⟨[], 1, [46, 47], [[45, 46, 47]]⟩,
  ⟨[(0, 3)], 1, [41, 44], [[41, 42, 44]]⟩,
  ⟨[(2, 3)], 2, [4, 6], [[5, 6, 46], [4, 5, 44]]⟩,
  ⟨[(1, 4)], 1, [27, 28], [[27, 28, 43]]⟩,
  ⟨[(0, 5)], 1, [31, 32], [[31, 32, 47]]⟩,
  ⟨[(0, 6)], 2, [25, 29], [[29, 30, 31], [25, 28, 30]]⟩,
  ⟨[(0, 6)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(1, 5)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(4, 5)], 1, [26, 37], [[26, 27, 37]]⟩,
  ⟨[(5, 6)], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[(5, 7)], 1, [33, 35], [[33, 35, 37]]⟩,
  ⟨[(5, 8)], 2, [24, 36], [[23, 24, 38], [33, 36, 38]]⟩,
  ⟨[(2, 7), (5, 8)], 2, [34, 40], [[34, 35, 39], [39, 40, 41]]⟩,
  ⟨[(5, 8)], 1, [18, 19], [[18, 19, 36]]⟩,
  ⟨[(2, 8)], 2, [17, 20], [[20, 21, 24], [17, 19, 21]]⟩,
  ⟨[(7, 9)], 1, [13, 14], [[13, 14, 34]]⟩,
  ⟨[(2, 10)], 2, [12, 15], [[12, 13, 16], [15, 16, 18]]⟩,
  ⟨[(2, 9), (5, 10)], 2, [9, 11], [[9, 10, 14], [10, 11, 40]]⟩,
  ⟨[(3, 9)], 2, [3, 7], [[7, 8, 11], [3, 4, 8]]⟩,
  ⟨[(0, 4), (1, 9), (2, 10), (4, 10), (6, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[8841, 9605769, 1161, 139629193, 17, 33, 561801, 273846921, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [17], [], [1], [], [], [0, 1], [], [], [2], [], [4], [], [4, 5], [], [], [8], [], [], [7, 8], [], [15], [], [], [], [20], [19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [4, 5, 7, 8, 9, 12, 13], [2, 6], [4, 5, 7, 8, 9, 12, 13, 14, 15, 16], [4, 5, 9], [15, 16], [7, 8, 12], [2, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16], [0, 1, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 24, 25], [22], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 24, 25, 27], [17, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0360


open D0360
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0360
namespace Bench.D0367
namespace D0367
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 18), (1, 19), (2, 3), (2, 19), (3, 4), (3, 16), (3, 19), (4, 5), (4, 14), (4, 16), (5, 6), (5, 14), (5, 20), (6, 7), (6, 20), (7, 8), (7, 17), (7, 20), (8, 9), (8, 13), (8, 17), (9, 10), (9, 13), (10, 11), (10, 12), (10, 13), (10, 15), (11, 15), (11, 18), (12, 13), (12, 14), (12, 15), (12, 17), (13, 17), (14, 15), (14, 16), (14, 17), (14, 20), (15, 16), (15, 18), (15, 19), (16, 19), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [42, 44, 45], [[42, 44, 45]]⟩,
  ⟨[(1, 2)], 1, [43, 47], [[43, 44, 47]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 47]]⟩,
  ⟨[(1, 4)], 1, [9, 10], [[9, 10, 45]]⟩,
  ⟨[(1, 4)], 2, [3, 6], [[3, 5, 7], [6, 7, 10]]⟩,
  ⟨[(2, 5)], 1, [31, 32], [[31, 32, 43]]⟩,
  ⟨[(0, 6)], 1, [38, 39], [[38, 39, 42]]⟩,
  ⟨[(5, 7)], 1, [27, 30], [[27, 30, 31]]⟩,
  ⟨[(6, 7)], 2, [28, 34], [[28, 30, 35], [34, 35, 38]]⟩,
  ⟨[(0, 8)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(3, 7)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(1, 6), (5, 7)], 2, [8, 12], [[8, 9, 13], [12, 13, 39]]⟩,
  ⟨[(3, 7)], 1, [29, 33], [[28, 29, 33]]⟩,
  ⟨[(0, 7)], 2, [37, 40], [[34, 36, 40], [33, 36, 37]]⟩,
  ⟨[(7, 8)], 1, [23, 24], [[23, 24, 37]]⟩,
  ⟨[(0, 9)], 2, [22, 25], [[22, 23, 26], [25, 26, 29]]⟩,
  ⟨[(0, 9)], 1, [19, 20], [[19, 20, 24]]⟩,
  ⟨[(7, 9)], 2, [21, 41], [[20, 21, 46], [40, 41, 46]]⟩,
  ⟨[(3, 9)], 2, [11, 16], [[11, 12, 15], [15, 16, 41]]⟩,
  ⟨[(3, 9)], 2, [14, 17], [[14, 16, 18], [17, 18, 21]]⟩,
  ⟨[(0, 5), (1, 4), (3, 6), (4, 6), (5, 9), (6, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[306858313, 9062729, 4425, 1112164681, 585, 1198409, 4, 33, 67913],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [15], [], [], [22], [], [], [22, 23], [], [], [13], [], [2], [], [], [0], [], [], [0, 1], [], [], [6], [], [7], [], [], [7, 8], [], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [7, 8, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [17], [6, 7, 8, 9, 11, 12], [6, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18], [13, 14], [0, 1, 2, 3, 4, 5], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 20, 22, 23, 24, 27], [22, 23, 24], [0, 1, 4], [15, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0367


open D0367
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0367
namespace Bench.D0370
namespace D0370
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 17), (3, 4), (3, 12), (3, 15), (3, 17), (3, 18), (4, 5), (4, 18), (5, 6), (5, 18), (5, 20), (6, 7), (6, 13), (6, 20), (7, 8), (7, 13), (8, 9), (8, 13), (8, 16), (9, 10), (9, 14), (9, 16), (10, 11), (10, 14), (11, 14), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 18), (12, 20), (13, 16), (13, 20), (14, 15), (14, 16), (14, 19), (15, 17), (15, 19), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 38, 40], [[33, 38, 40]]⟩,
  ⟨[(1, 2)], 1, [37, 47], [[37, 38, 47]]⟩,
  ⟨[(0, 3)], 1, [36, 39], [[33, 36, 39]]⟩,
  ⟨[(2, 4)], 1, [9, 12], [[9, 12, 37]]⟩,
  ⟨[(3, 5)], 1, [34, 42], [[34, 36, 42]]⟩,
  ⟨[(4, 6)], 2, [10, 41], [[34, 35, 41], [9, 10, 35]]⟩,
  ⟨[(5, 6)], 1, [11, 44], [[10, 11, 44]]⟩,
  ⟨[(5, 6)], 2, [43, 46], [[44, 45, 46], [41, 43, 45]]⟩,
  ⟨[(0, 7)], 1, [16, 17], [[16, 17, 47]]⟩,
  ⟨[(1, 7)], 2, [15, 19], [[15, 17, 20], [19, 20, 40]]⟩,
  ⟨[(2, 8)], 1, [24, 25], [[24, 25, 39]]⟩,
  ⟨[(4, 8)], 2, [23, 27], [[23, 25, 28], [27, 28, 42]]⟩,
  ⟨[(2, 8), (4, 9)], 2, [18, 21], [[21, 22, 24], [18, 19, 22]]⟩,
  ⟨[(1, 8), (3, 9)], 2, [8, 13], [[8, 12, 14], [13, 14, 16]]⟩,
  ⟨[(6, 9)], 1, [31, 32], [[31, 32, 43]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(0, 9)], 2, [0, 4], [[4, 5, 46], [0, 2, 5]]⟩,
  ⟨[(0, 9), (4, 10)], 2, [26, 29], [[29, 30, 31], [26, 27, 30]]⟩,
  ⟨[(4, 9), (5, 10)], 2, [3, 6], [[6, 7, 11], [3, 4, 7]]⟩,
  ⟨[(1, 9), (2, 10), (3, 8), (4, 6), (5, 7), (6, 9), (7, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 565577, 145006921, 1097, 35955017, 17, 4169, 4, 139593],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [5], [], [1], [], [], [], [0, 1], [], [], [8], [], [8, 9], [], [], [], [15], [], [11], [], [10, 11], [], [], [], [12], [], [3], [2, 3], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [8, 9, 15, 16, 17, 24, 26, 27], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 23, 24, 25, 26, 27], [22], [8, 9, 10, 11, 14, 15, 16, 17, 24, 25, 26, 27], [24], [8, 9, 17, 24, 26], [10, 11, 14], [15, 16], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27], [12, 13], [0, 1, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 20], [0, 1, 4, 5, 18, 20], [4, 5], [8, 9, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0370


open D0370
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0370
namespace Bench.D0372
namespace D0372
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 14), (1, 19), (1, 20), (2, 3), (2, 14), (2, 15), (3, 4), (3, 15), (4, 5), (4, 15), (4, 16), (5, 6), (5, 12), (5, 16), (6, 7), (6, 12), (7, 8), (7, 12), (7, 13), (8, 9), (8, 13), (8, 18), (9, 10), (9, 17), (9, 18), (10, 11), (10, 17), (11, 17), (11, 20), (12, 13), (12, 14), (12, 16), (12, 19), (13, 18), (13, 19), (14, 15), (14, 16), (14, 19), (15, 16), (17, 18), (17, 19), (17, 20), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [5, 6, 47], [[5, 6, 47]]⟩,
  ⟨[], 1, [44, 45], [[44, 45, 47]]⟩,
  ⟨[(2, 3)], 1, [43, 46], [[43, 44, 46]]⟩,
  ⟨[], 1, [37, 38], [[37, 38, 46]]⟩,
  ⟨[(0, 5)], 1, [4, 41], [[4, 5, 41]]⟩,
  ⟨[(0, 5)], 2, [33, 34], [[34, 36, 41], [33, 36, 38]]⟩,
  ⟨[(4, 6)], 1, [24, 25], [[24, 25, 37]]⟩,
  ⟨[(5, 7)], 2, [20, 21], [[21, 22, 33], [20, 22, 24]]⟩,
  ⟨[(1, 7)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(2, 7)], 2, [31], [[31, 32, 45]]⟩,
  ⟨[(0, 7)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[], 1, [9, 39], [[8, 9, 39]]⟩,
  ⟨[(4, 8)], 2, [35, 42], [[34, 35, 40], [39, 40, 42]]⟩,
  ⟨[(3, 8), (5, 9)], 2, [23, 27], [[23, 25, 28], [27, 28, 43]]⟩,
  ⟨[(5, 9)], 1, [13, 14], [[13, 14, 42]]⟩,
  ⟨[(3, 9)], 2, [12, 16], [[12, 14, 17], [16, 17, 35]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [26, 29], [[29, 30, 31], [26, 27, 30]]⟩,
  ⟨[(3, 9), (4, 10)], 2, [7, 10], [[10, 11, 13], [7, 9, 11]]⟩,
  ⟨[(1, 9), (5, 10)], 2, [15, 18], [[18, 19, 21], [15, 16, 19]]⟩,
  ⟨[(0, 2), (1, 7), (2, 7), (3, 5), (4, 7), (5, 9), (6, 10), (7, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[70793, 4494473, 17, 521, 17545, 143955081, 34903177, 33, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [17], [], [14], [], [], [3], [], [2, 3], [], [], [], [6], [], [1], [], [0, 1], [], [], [19], [], [], [], [9], [], [5], [4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 18], [2, 3, 6, 7, 8, 11, 12, 13, 14], [6, 7], [2, 3, 6, 7, 8, 11, 12, 13, 14, 21, 23], [19, 20], [0, 1, 2, 3, 6, 7, 8, 11, 12, 13, 14, 18, 21, 22, 23], [13, 14], [2, 3, 8, 12, 13, 14], [23], [2, 3, 8], [9, 10], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 6, 7, 8, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24], [17, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0372


open D0372
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0372
namespace Bench.D0377
namespace D0377
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 12), (1, 20), (2, 3), (2, 12), (2, 17), (2, 19), (3, 4), (3, 15), (3, 19), (4, 5), (4, 15), (4, 16), (5, 6), (5, 16), (6, 7), (6, 14), (6, 16), (7, 8), (7, 14), (8, 9), (8, 13), (8, 14), (9, 10), (9, 13), (9, 18), (10, 11), (10, 18), (11, 18), (11, 20), (12, 17), (12, 18), (12, 20), (13, 14), (13, 15), (13, 17), (13, 18), (13, 19), (14, 15), (14, 16), (15, 16), (15, 19), (17, 18), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 35], [[4, 5, 35]]⟩,
  ⟨[(0, 2)], 2, [31, 34], [[34, 35, 47], [31, 32, 47]]⟩,
  ⟨[], 1, [33, 45], [[33, 34, 45]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 45]]⟩,
  ⟨[(4, 5)], 1, [40, 46], [[38, 40, 46]]⟩,
  ⟨[(3, 5)], 2, [7, 9], [[8, 9, 46], [7, 8, 33]]⟩,
  ⟨[(0, 6)], 2, [3], [[3, 4, 7]]⟩,
  ⟨[(2, 5)], 1, [29, 30], [[29, 30, 31]]⟩,
  ⟨[(4, 5)], 2, [26, 27], [[26, 28, 30], [27, 28, 39]]⟩,
  ⟨[(0, 6)], 1, [6, 12], [[6, 9, 12]]⟩,
  ⟨[(3, 6)], 2, [11, 37], [[11, 12, 44], [37, 40, 44]]⟩,
  ⟨[(0, 7)], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[(0, 7)], 2, [25, 41], [[24, 25, 36], [36, 37, 41]]⟩,
  ⟨[], 1, [42, 43], [[41, 42, 43]]⟩,
  ⟨[(6, 8)], 2, [10, 15], [[14, 15, 43], [10, 11, 14]]⟩,
  ⟨[], 1, [13, 17], [[13, 15, 17]]⟩,
  ⟨[(6, 9)], 2, [16, 19], [[16, 17, 20], [19, 20, 42]]⟩,
  ⟨[(7, 9)], 2, [18, 21], [[18, 19, 22], [21, 22, 25]]⟩,
  ⟨[(0, 1), (1, 2), (2, 3), (3, 8), (4, 6), (5, 7), (6, 9), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 19211337, 599113, 2121, 33865, 265, 279258185, 521, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [26], [], [17], [], [], [], [], [13], [], [6], [], [], [4], [], [], [2, 4], [], [0], [], [], [0, 1], [], [10], [], [], [14], [14, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [17, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22], [25, 26], [0, 1, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 18, 20], [10, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13], [2, 3, 4, 5, 6, 7], [2, 3, 4], [5, 6], [11, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 20, 21], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0377


open D0377
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0377
namespace Bench.D0379
namespace D0379
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 13), (2, 18), (2, 19), (3, 4), (3, 13), (4, 5), (4, 13), (4, 17), (5, 6), (5, 16), (5, 17), (6, 7), (6, 16), (7, 8), (7, 12), (7, 16), (8, 9), (8, 12), (9, 10), (9, 12), (9, 14), (9, 15), (10, 11), (10, 14), (11, 14), (11, 20), (12, 15), (12, 16), (13, 15), (13, 17), (13, 18), (14, 15), (14, 18), (14, 19), (14, 20), (15, 16), (15, 17), (15, 18), (16, 17), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[], 1, [31, 41], [[31, 32, 41]]⟩,
  ⟨[], 1, [40, 47], [[40, 41, 47]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[0, 2, 5], [4, 5, 47]]⟩,
  ⟨[], 1, [3, 9], [[3, 4, 9]]⟩,
  ⟨[(0, 3)], 2, [8, 39], [[8, 9, 46], [39, 40, 46]]⟩,
  ⟨[(3, 4)], 1, [7, 37], [[7, 8, 37]]⟩,
  ⟨[(3, 4)], 2, [35, 38], [[35, 37, 44], [38, 39, 44]]⟩,
  ⟨[(4, 5)], 1, [36, 43], [[35, 36, 43]]⟩,
  ⟨[], 1, [42, 45], [[42, 43, 45]]⟩,
  ⟨[(6, 7)], 1, [33, 34], [[33, 34, 42]]⟩,
  ⟨[(4, 8)], 2, [26, 27], [[26, 28, 33], [27, 28, 38]]⟩,
  ⟨[(1, 7)], 2, [25, 29], [[25, 27, 30], [29, 30, 31]]⟩,
  ⟨[(6, 8)], 1, [16, 17], [[16, 17, 45]]⟩,
  ⟨[(5, 8)], 2, [12, 13], [[13, 14, 36], [12, 14, 17]]⟩,
  ⟨[(3, 8)], 2, [6, 10], [[10, 11, 13], [6, 7, 11]]⟩,
  ⟨[(4, 9)], 1, [21, 22], [[21, 22, 34]]⟩,
  ⟨[(1, 10)], 2, [20, 23], [[20, 21, 24], [23, 24, 26]]⟩,
  ⟨[(1, 9), (5, 10)], 2, [15, 18], [[18, 19, 22], [15, 16, 19]]⟩,
  ⟨[(0, 2), (1, 2), (2, 8), (3, 4), (5, 9), (6, 10), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2397257, 137, 143955017, 278172745, 70729, 17481, 265, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [23], [], [], [], [22], [], [6], [], [5, 6], [], [], [], [8], [], [1], [], [], [0, 1], [], [2], [], [2, 3], [], [], [], [10], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [2, 3, 12], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 16], [5, 6, 7], [19], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 12, 14], [0, 1, 2, 3, 4, 8, 9, 12, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 16, 17, 19], [8, 9], [20, 22], [23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0379


open D0379
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0379
noncomputable def D0354seed1_0 := weave 18 Bench.D0354.init Bench.D0358.init
noncomputable def D0354seed1_1 := weave 18 Bench.D0360.init Bench.D0367.init
noncomputable def D0354seed1_2 := weave 18 Bench.D0370.init Bench.D0372.init
noncomputable def D0354seed1_3 := weave 18 Bench.D0377.init Bench.D0379.init
noncomputable def D0354seed2_0 := weave 19 D0354seed1_0 D0354seed1_1
noncomputable def D0354seed2_1 := weave 19 D0354seed1_2 D0354seed1_3
noncomputable def D0354seed3_0 := weave 20 D0354seed2_0 D0354seed2_1
theorem D0354v0 : Verified Wide12x3.dims Wide12x3.wires D0354seed3_0 0 D0354seed3_0 := start _ _ _
theorem D0354ck7 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 7 D0354seed3_0 = true := by decide +kernel
theorem D0354v7 : Verified Wide12x3.dims Wide12x3.wires D0354seed3_0 7 (validMask Wide12x3.dims) := chunk_verified (n:=7) Wide12x3.good Wide12x3.perm D0354v0 D0354ck7
theorem D0354split3_0 : Full Wide12x2.dims Wide12x2.wires D0354seed2_0 7 ∧ Full Wide12x2.dims Wide12x2.wires D0354seed2_1 7 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0354v7
theorem D0354split2_0 : Full Wide12x1.dims Wide12x1.wires D0354seed1_0 7 ∧ Full Wide12x1.dims Wide12x1.wires D0354seed1_1 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0354split3_0.1
theorem D0354split2_1 : Full Wide12x1.dims Wide12x1.wires D0354seed1_2 7 ∧ Full Wide12x1.dims Wide12x1.wires D0354seed1_3 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0354split3_0.2
theorem D0354split1_0 : Full gs net Bench.D0354.init 7 ∧ Full gs net Bench.D0358.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0354split2_0.1
theorem D0354split1_1 : Full gs net Bench.D0360.init 7 ∧ Full gs net Bench.D0367.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0354split2_0.2
theorem D0354split1_2 : Full gs net Bench.D0370.init 7 ∧ Full gs net Bench.D0372.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0354split2_1.1
theorem D0354split1_3 : Full gs net Bench.D0377.init 7 ∧ Full gs net Bench.D0379.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0354split2_1.2
theorem Bench.D0354.result : Certified Bench.D0354.D0354.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0354.program_ok routing D0354split1_0.1
#print axioms Bench.D0354.result
theorem Bench.D0358.result : Certified Bench.D0358.D0358.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0358.program_ok routing D0354split1_0.2
#print axioms Bench.D0358.result
theorem Bench.D0360.result : Certified Bench.D0360.D0360.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0360.program_ok routing D0354split1_1.1
#print axioms Bench.D0360.result
theorem Bench.D0367.result : Certified Bench.D0367.D0367.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0367.program_ok routing D0354split1_1.2
#print axioms Bench.D0367.result
theorem Bench.D0370.result : Certified Bench.D0370.D0370.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0370.program_ok routing D0354split1_2.1
#print axioms Bench.D0370.result
theorem Bench.D0372.result : Certified Bench.D0372.D0372.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0372.program_ok routing D0354split1_2.2
#print axioms Bench.D0372.result
theorem Bench.D0377.result : Certified Bench.D0377.D0377.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0377.program_ok routing D0354split1_3.1
#print axioms Bench.D0377.result
theorem Bench.D0379.result : Certified Bench.D0379.D0379.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0379.program_ok routing D0354split1_3.2
#print axioms Bench.D0379.result
