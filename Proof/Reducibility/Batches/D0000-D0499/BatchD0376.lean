import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0376
namespace D0376
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 12), (1, 20), (2, 3), (2, 12), (2, 15), (3, 4), (3, 15), (3, 17), (4, 5), (4, 13), (4, 17), (5, 6), (5, 13), (6, 7), (6, 13), (6, 19), (7, 8), (7, 18), (7, 19), (8, 9), (8, 14), (8, 18), (9, 10), (9, 14), (10, 11), (10, 14), (10, 16), (11, 16), (11, 20), (12, 14), (12, 15), (12, 16), (12, 18), (12, 20), (13, 17), (13, 19), (14, 16), (14, 18), (15, 17), (15, 18), (16, 20), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [45, 46, 47], [[45, 46, 47]]⟩,
  ⟨[(1, 2)], 1, [38, 39], [[38, 39, 46]]⟩,
  ⟨[(2, 3)], 1, [13, 14], [[13, 14, 38]]⟩,
  ⟨[], 1, [9, 11], [[9, 11, 14]]⟩,
  ⟨[(0, 4)], 2, [10, 43], [[10, 11, 42], [42, 43, 45]]⟩,
  ⟨[(2, 5)], 1, [18, 19], [[18, 19, 39]]⟩,
  ⟨[(1, 5)], 2, [17, 21], [[17, 19, 22], [21, 22, 47]]⟩,
  ⟨[(4, 6)], 1, [6, 8], [[6, 8, 10]]⟩,
  ⟨[(2, 6)], 2, [7, 36], [[34, 36, 43], [7, 8, 34]]⟩,
  ⟨[(6, 7)], 1, [3, 4], [[3, 4, 7]]⟩,
  ⟨[], 1, [5, 37], [[4, 5, 37]]⟩,
  ⟨[], 1, [35, 44], [[35, 37, 44]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 44]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(8, 10)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(6, 10)], 2, [40, 41], [[33, 35, 40], [33, 36, 41]]⟩,
  ⟨[(8, 10)], 2, [28, 29], [[29, 30, 40], [28, 30, 31]]⟩,
  ⟨[(4, 9), (8, 10)], 2, [20, 24], [[24, 25, 41], [20, 21, 25]]⟩,
  ⟨[(1, 9), (3, 10)], 2, [12, 15], [[12, 13, 16], [15, 16, 18]]⟩,
  ⟨[(3, 9), (8, 10)], 2, [23, 26], [[23, 24, 27], [26, 27, 29]]⟩,
  ⟨[(0, 6), (1, 7), (3, 6), (4, 6), (5, 8), (6, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 8777, 17994313, 265, 1150456393, 2121, 2265673, 561737, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [10], [], [15], [], [], [18], [], [], [], [24], [], [2], [], [2, 3], [], [], [], [19], [], [], [5], [], [0], [], [0, 1], [], [7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4, 5, 9, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [15, 17], [0, 1, 2, 3, 4, 5, 6, 8, 9, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [10, 14], [24, 25], [2, 3, 21], [0, 1, 6], [4, 5], [18, 22], [2, 3, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 19, 20, 21, 24, 25, 26, 27], [2, 3, 21, 24, 25, 26], [19, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0376


open D0376
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0376
namespace Bench.D0378
namespace D0378
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 13), (2, 17), (2, 18), (2, 19), (3, 4), (3, 13), (4, 5), (4, 12), (4, 13), (5, 6), (5, 12), (6, 7), (6, 12), (6, 16), (7, 8), (7, 14), (7, 16), (8, 9), (8, 14), (9, 10), (9, 14), (9, 15), (10, 11), (10, 15), (11, 15), (11, 20), (12, 13), (12, 16), (12, 19), (13, 19), (14, 15), (14, 16), (14, 17), (14, 19), (15, 17), (15, 18), (15, 20), (16, 19), (17, 18), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [8, 10, 46], [[8, 10, 46]]⟩,
  ⟨[], 1, [39, 40], [[39, 40, 46]]⟩,
  ⟨[(0, 3)], 1, [9, 45], [[8, 9, 45]]⟩,
  ⟨[(2, 3)], 2, [37, 42], [[41, 42, 45], [37, 39, 41]]⟩,
  ⟨[(0, 4)], 1, [38, 44], [[38, 40, 44]]⟩,
  ⟨[(1, 5)], 1, [7, 36], [[7, 10, 36]]⟩,
  ⟨[(1, 5)], 2, [33, 34], [[34, 35, 44], [33, 35, 36]]⟩,
  ⟨[(4, 6)], 1, [22, 23], [[22, 23, 38]]⟩,
  ⟨[(4, 6)], 2, [18, 19], [[18, 20, 23], [19, 20, 34]]⟩,
  ⟨[(0, 7)], 1, [43, 47], [[42, 43, 47]]⟩,
  ⟨[(2, 7)], 2, [3, 5], [[4, 5, 47], [3, 4, 9]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(2, 8)], 2, [31], [[31, 32, 43]]⟩,
  ⟨[(5, 8)], 1, [14, 15], [[14, 15, 33]]⟩,
  ⟨[(0, 9)], 2, [13, 16], [[16, 17, 19], [13, 14, 17]]⟩,
  ⟨[(0, 8), (1, 9)], 2, [6, 11], [[6, 7, 12], [11, 12, 15]]⟩,
  ⟨[(5, 9)], 1, [29, 30], [[29, 30, 31]]⟩,
  ⟨[(3, 9)], 2, [26, 27], [[26, 28, 30], [27, 28, 37]]⟩,
  ⟨[(4, 9)], 2, [21, 24], [[21, 22, 25], [24, 25, 27]]⟩,
  ⟨[(0, 2), (1, 7), (2, 8), (3, 5), (4, 8), (5, 7), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18505, 137, 4532297, 287647817, 1124425, 265, 17, 1033, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [12], [], [], [], [14], [], [], [5], [], [], [5, 6], [], [8], [], [7, 8], [], [], [], [16], [], [0], [], [0, 1], [], [], [2], [2, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6, 9], [7, 8, 17], [5, 6, 9, 20, 21], [21], [0, 1, 3], [16, 18], [5, 6, 7, 8, 9, 16, 17, 18, 19, 20, 21, 22, 26, 27], [5, 6, 7, 8, 9, 16, 17, 18, 19, 20, 21, 22], [0, 1, 3, 5, 6, 7, 8, 9, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27], [0, 1, 3, 5, 6, 7, 8, 9, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 3, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6, 7, 8, 9, 17, 19, 20, 21], [14, 25], [27], [12, 13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0378


open D0378
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0378
namespace Bench.D0384
namespace D0384
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 13), (1, 18), (1, 20), (2, 3), (2, 18), (3, 4), (3, 17), (3, 18), (4, 5), (4, 16), (4, 17), (5, 6), (5, 14), (5, 16), (6, 7), (6, 14), (7, 8), (7, 12), (7, 14), (8, 9), (8, 12), (9, 10), (9, 12), (9, 15), (9, 19), (10, 11), (10, 15), (11, 15), (11, 20), (12, 14), (12, 19), (13, 14), (13, 16), (13, 17), (13, 18), (13, 19), (13, 20), (14, 16), (14, 19), (15, 19), (15, 20), (16, 17), (17, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [10, 11, 46], [[10, 11, 46]]⟩,
  ⟨[], 1, [37, 38], [[37, 38, 46]]⟩,
  ⟨[(0, 3)], 1, [9, 14], [[9, 10, 14]]⟩,
  ⟨[(2, 3)], 2, [13, 36], [[36, 37, 45], [13, 14, 45]]⟩,
  ⟨[], 1, [35, 41], [[35, 36, 41]]⟩,
  ⟨[(4, 5)], 1, [39, 42], [[35, 39, 42]]⟩,
  ⟨[(5, 6)], 1, [40, 47], [[39, 40, 47]]⟩,
  ⟨[(6, 7)], 1, [4, 6], [[4, 6, 40]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(6, 8)], 2, [31, 43], [[31, 32, 44], [43, 44, 47]]⟩,
  ⟨[(3, 8), (4, 9)], 2, [12, 16], [[16, 17, 41], [12, 13, 17]]⟩,
  ⟨[(0, 8), (7, 9)], 2, [5], [[4, 5, 38]]⟩,
  ⟨[(5, 8)], 1, [33, 34], [[33, 34, 42]]⟩,
  ⟨[(4, 8)], 2, [26, 27], [[26, 28, 34], [27, 28, 43]]⟩,
  ⟨[(1, 8), (5, 9)], 2, [3, 7], [[7, 8, 11], [3, 5, 8]]⟩,
  ⟨[(3, 8), (5, 9)], 2, [25, 29], [[29, 30, 31], [25, 27, 30]]⟩,
  ⟨[(4, 9)], 1, [21, 22], [[21, 22, 33]]⟩,
  ⟨[(7, 9)], 2, [15, 18], [[15, 16, 19], [18, 19, 22]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [20, 23], [[20, 21, 24], [23, 24, 26]]⟩,
  ⟨[(0, 6), (1, 3), (2, 5), (3, 5), (4, 6), (6, 7), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2396809, 17, 70281, 143954569, 8841, 1161, 33, 278172297, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [18], [], [8], [], [], [7, 8], [], [], [25], [], [], [14], [], [2], [], [], [2, 3], [], [0], [], [0, 1], [], [], [], [6], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4], [0, 1, 9], [7, 8, 12, 13, 14, 22, 23, 24, 25, 26, 27], [7, 8, 12, 23, 24, 25, 26, 27], [7, 8, 12, 26, 27], [12], [0, 1, 2, 3, 4, 7, 8, 9, 11, 12, 13, 14, 21, 22, 23, 24, 25, 26, 27], [18, 19], [13, 14], [0, 1, 2, 3, 4, 9, 11], [10], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [24, 25], [7, 8, 27], [0, 1, 2, 3, 4, 7, 8, 9, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0384


open D0384
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0384
namespace Bench.D0386
namespace D0386
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 17), (2, 19), (3, 4), (3, 16), (3, 17), (4, 5), (4, 15), (4, 16), (5, 6), (5, 15), (6, 7), (6, 12), (6, 15), (7, 8), (7, 12), (7, 13), (8, 9), (8, 13), (9, 10), (9, 13), (9, 14), (9, 18), (10, 11), (10, 18), (11, 18), (11, 20), (12, 13), (12, 14), (12, 15), (13, 14), (14, 15), (14, 16), (14, 17), (14, 18), (15, 16), (16, 17), (17, 18), (17, 19), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 5, 47], [[4, 5, 47]]⟩,
  ⟨[], 1, [45, 46], [[45, 46, 47]]⟩,
  ⟨[(2, 3)], 1, [43, 44], [[43, 44, 45]]⟩,
  ⟨[(0, 3)], 2, [3, 7], [[3, 4, 8], [7, 8, 44]]⟩,
  ⟨[(2, 4)], 1, [31, 32], [[31, 32, 46]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(1, 4)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(0, 4)], 1, [39, 40], [[39, 40, 43]]⟩,
  ⟨[(4, 5)], 1, [38, 42], [[38, 39, 42]]⟩,
  ⟨[(2, 5)], 2, [6, 10], [[6, 7, 11], [10, 11, 42]]⟩,
  ⟨[(2, 6)], 1, [37, 41], [[37, 38, 41]]⟩,
  ⟨[(2, 6)], 2, [9, 13], [[13, 14, 41], [9, 10, 14]]⟩,
  ⟨[(2, 7)], 1, [34, 35], [[34, 35, 37]]⟩,
  ⟨[(7, 8)], 1, [33, 36], [[33, 34, 36]]⟩,
  ⟨[(4, 8)], 2, [26, 28], [[27, 28, 40], [26, 27, 36]]⟩,
  ⟨[(4, 9)], 1, [21, 22], [[21, 22, 33]]⟩,
  ⟨[(7, 10)], 2, [17, 19], [[17, 18, 21], [18, 19, 35]]⟩,
  ⟨[(2, 9)], 2, [12, 15], [[15, 16, 19], [12, 13, 16]]⟩,
  ⟨[(1, 9), (4, 10)], 2, [25, 29], [[25, 28, 30], [29, 30, 31]]⟩,
  ⟨[(7, 9), (8, 10)], 2, [20, 23], [[23, 24, 26], [20, 22, 24]]⟩,
  ⟨[(1, 3), (2, 5), (3, 6), (4, 6), (5, 6), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[299593, 4362825, 143823433, 8777, 1097, 137, 278041161, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [20], [], [], [23], [], [], [16], [], [], [14], [], [5], [], [], [4, 5], [], [6], [], [], [1], [], [0, 1], [], [], [], [2], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27], [6, 8], [0, 1, 6, 8, 10, 11], [4, 5, 7], [0, 1, 10], [0, 1, 4, 5, 6, 7, 8, 10, 11, 12], [0, 1, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15], [0, 1, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18], [9], [13, 14], [16, 17], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [23, 24], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 25], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27], [20, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0386


open D0386
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0386
namespace Bench.D0387
namespace D0387
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 19), (3, 4), (3, 16), (3, 18), (3, 19), (4, 5), (4, 16), (5, 6), (5, 13), (5, 16), (6, 7), (6, 13), (7, 8), (7, 13), (7, 14), (8, 9), (8, 14), (8, 15), (9, 10), (9, 15), (9, 17), (10, 11), (10, 12), (10, 17), (11, 12), (11, 20), (12, 17), (12, 19), (12, 20), (13, 14), (13, 16), (14, 15), (14, 16), (15, 16), (15, 17), (15, 18), (16, 18), (17, 18), (17, 19), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [41, 42, 44], [[41, 42, 44]]⟩,
  ⟨[], 1, [45, 46], [[44, 45, 46]]⟩,
  ⟨[(2, 3)], 1, [33, 34], [[33, 34, 45]]⟩,
  ⟨[(0, 4)], 1, [26, 27], [[26, 27, 41]]⟩,
  ⟨[(3, 4)], 2, [25, 29], [[25, 27, 30], [29, 30, 33]]⟩,
  ⟨[(0, 5)], 1, [35, 47], [[34, 35, 47]]⟩,
  ⟨[(0, 6)], 2, [28, 32], [[31, 32, 35], [28, 29, 31]]⟩,
  ⟨[(2, 6)], 1, [10, 11], [[10, 11, 46]]⟩,
  ⟨[(1, 7)], 2, [9, 40], [[40, 42, 43], [9, 10, 43]]⟩,
  ⟨[(2, 7)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(0, 6)], 2, [0, 4], [[4, 5, 47], [0, 2, 5]]⟩,
  ⟨[(1, 6)], 2, [3, 6], [[3, 4, 7], [6, 7, 11]]⟩,
  ⟨[(3, 7)], 1, [22, 24], [[22, 24, 26]]⟩,
  ⟨[(2, 7)], 2, [23, 39], [[23, 24, 38], [38, 39, 40]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 39]]⟩,
  ⟨[(7, 9)], 2, [19, 20], [[20, 21, 36], [19, 21, 23]]⟩,
  ⟨[(7, 9)], 1, [15, 16], [[15, 16, 37]]⟩,
  ⟨[(7, 10)], 2, [14, 17], [[17, 18, 20], [14, 15, 18]]⟩,
  ⟨[(0, 9), (7, 10)], 2, [8, 12], [[12, 13, 16], [8, 9, 13]]⟩,
  ⟨[(0, 1), (1, 6), (2, 3), (3, 9), (4, 10), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[575295817, 37193, 2249033, 17453385, 585, 139088201, 1097, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [14], [], [11], [], [], [], [11, 12], [], [1], [], [], [0, 1], [], [3], [], [2, 3], [], [], [6], [], [], [10], [], [], [], [22], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27], [2, 3, 5], [0, 1, 4], [6, 8], [0, 1, 2, 3, 4, 5, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 24, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 24, 26, 27], [11, 12, 18], [13, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0387


open D0387
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0387
namespace Bench.D0388
namespace D0388
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 12), (2, 19), (3, 4), (3, 12), (3, 18), (4, 5), (4, 18), (5, 6), (5, 13), (5, 18), (6, 7), (6, 13), (6, 14), (7, 8), (7, 14), (8, 9), (8, 14), (8, 15), (8, 16), (9, 10), (9, 16), (9, 17), (10, 11), (10, 17), (11, 17), (11, 20), (12, 13), (12, 14), (12, 15), (12, 18), (12, 19), (13, 14), (13, 18), (14, 15), (15, 16), (15, 19), (16, 17), (16, 19), (17, 19), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [41, 42, 44], [[41, 42, 44]]⟩,
  ⟨[(0, 2)], 1, [24, 25], [[24, 25, 41]]⟩,
  ⟨[(1, 3)], 1, [35, 37], [[35, 37, 42]]⟩,
  ⟨[(2, 4)], 2, [23, 34], [[23, 24, 40], [34, 35, 40]]⟩,
  ⟨[(0, 4)], 1, [43, 45], [[43, 44, 45]]⟩,
  ⟨[], 1, [46, 47], [[45, 46, 47]]⟩,
  ⟨[(5, 6)], 1, [31, 32], [[31, 32, 46]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(5, 6)], 2, [0, 4], [[0, 2, 5], [4, 5, 47]]⟩,
  ⟨[(2, 6)], 2, [3, 7], [[7, 8, 37], [3, 4, 8]]⟩,
  ⟨[(1, 6), (4, 7)], 2, [22, 28], [[27, 28, 43], [22, 25, 27]]⟩,
  ⟨[(4, 7)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[], 1, [11, 36], [[10, 11, 36]]⟩,
  ⟨[(0, 8)], 2, [38, 39], [[33, 34, 38], [33, 36, 39]]⟩,
  ⟨[(8, 9)], 1, [18, 19], [[18, 19, 38]]⟩,
  ⟨[(3, 9)], 2, [17, 20], [[20, 21, 23], [17, 19, 21]]⟩,
  ⟨[(3, 9), (8, 10)], 2, [14, 16], [[15, 16, 39], [14, 15, 18]]⟩,
  ⟨[(4, 9), (5, 10)], 2, [26, 29], [[26, 28, 30], [29, 30, 31]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [9, 12], [[9, 11, 13], [12, 13, 16]]⟩,
  ⟨[(0, 2), (2, 7), (3, 9), (4, 10), (5, 10), (6, 9), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 37449, 545353, 17977929, 34755145, 273830473, 2121, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [17], [], [], [16], [], [12], [], [], [0], [], [], [0, 1], [], [5], [], [], [7], [], [6, 7], [], [], [], [14], [], [], [2], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 4, 10, 11, 12], [0, 1, 4, 5, 8, 9, 10, 11, 12], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 23, 24], [11, 12], [15, 16], [5, 8], [0, 1, 4], [6, 7, 23], [26], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 23, 24, 25], [13, 14], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 23, 24, 25, 26, 27], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24, 25, 26, 27], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27], [17, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0388


open D0388
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0388
namespace Bench.D0389
namespace D0389
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 15), (1, 20), (2, 3), (2, 15), (2, 18), (3, 4), (3, 18), (4, 5), (4, 12), (4, 14), (4, 18), (5, 6), (5, 14), (6, 7), (6, 13), (6, 14), (7, 8), (7, 13), (7, 19), (8, 9), (8, 19), (9, 10), (9, 16), (9, 17), (9, 19), (10, 11), (10, 17), (11, 17), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 18), (12, 19), (13, 14), (13, 19), (15, 16), (15, 17), (15, 18), (15, 20), (16, 17), (16, 19), (17, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 38, 46], [[36, 38, 46]]⟩,
  ⟨[], 1, [26, 28], [[26, 28, 46]]⟩,
  ⟨[(2, 3)], 1, [27, 45], [[26, 27, 45]]⟩,
  ⟨[(0, 3)], 2, [35, 42], [[35, 36, 41], [41, 42, 45]]⟩,
  ⟨[], 1, [44, 47], [[42, 44, 47]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 47]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(4, 5)], 2, [0, 4], [[4, 5, 44], [0, 2, 5]]⟩,
  ⟨[(0, 5), (4, 6)], 2, [25, 29], [[25, 27, 30], [29, 30, 31]]⟩,
  ⟨[(3, 6)], 1, [37, 43], [[35, 37, 43]]⟩,
  ⟨[(4, 6)], 2, [3, 8], [[7, 8, 43], [3, 4, 7]]⟩,
  ⟨[], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[(4, 7)], 2, [9, 12], [[12, 14, 37], [9, 10, 14]]⟩,
  ⟨[(1, 8)], 1, [33, 40], [[33, 38, 40]]⟩,
  ⟨[(1, 9)], 2, [13, 39], [[12, 13, 34], [33, 34, 39]]⟩,
  ⟨[(1, 9)], 1, [21, 22], [[21, 22, 40]]⟩,
  ⟨[(1, 10)], 2, [17, 19], [[17, 18, 21], [18, 19, 39]]⟩,
  ⟨[(8, 9)], 2, [11, 15], [[11, 13, 16], [15, 16, 19]]⟩,
  ⟨[(1, 9), (2, 10)], 2, [20, 23], [[20, 22, 24], [23, 24, 28]]⟩,
  ⟨[(1, 6), (2, 4), (3, 7), (4, 6), (5, 6), (6, 8), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 297545, 8777, 17, 76712521, 143821385, 265, 4360777, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [19], [], [14], [], [], [12], [], [], [], [11, 12], [], [2], [], [], [2, 3], [], [4], [], [], [0], [], [], [], [0, 1], [], [16], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27], [2, 3, 5, 7, 8], [7], [10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 26, 27], [10, 11, 12], [2, 3, 4, 5, 6, 7, 8, 9], [2, 3, 5], [4, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 23, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 23, 24, 25, 26, 27], [13, 14], [18, 19], [25], [0, 1, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0389


open D0389
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0389
namespace Bench.D0390
namespace D0390
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 13), (1, 19), (1, 20), (2, 3), (2, 13), (3, 4), (3, 13), (3, 16), (4, 5), (4, 15), (4, 16), (5, 6), (5, 15), (6, 7), (6, 14), (6, 15), (7, 8), (7, 14), (7, 18), (8, 9), (8, 12), (8, 18), (9, 10), (9, 12), (10, 11), (10, 12), (10, 17), (11, 17), (11, 20), (12, 17), (12, 18), (13, 14), (13, 16), (13, 19), (14, 15), (14, 16), (14, 18), (14, 19), (15, 16), (17, 18), (17, 20), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [43, 44, 46], [[43, 44, 46]]⟩,
  ⟨[], 1, [45, 47], [[45, 46, 47]]⟩,
  ⟨[(2, 3)], 1, [40, 41], [[40, 41, 45]]⟩,
  ⟨[(0, 4)], 1, [33, 34], [[33, 34, 43]]⟩,
  ⟨[(3, 5)], 1, [21, 22], [[21, 22, 40]]⟩,
  ⟨[(3, 5)], 2, [20, 24], [[20, 22, 25], [24, 25, 34]]⟩,
  ⟨[(2, 6)], 1, [5, 6], [[5, 6, 47]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(1, 7)], 2, [31], [[31, 32, 44]]⟩,
  ⟨[(4, 7)], 1, [29, 30], [[29, 30, 33]]⟩,
  ⟨[(2, 8)], 2, [23, 26], [[26, 27, 29], [23, 24, 27]]⟩,
  ⟨[(2, 7), (4, 8)], 2, [28], [[28, 30, 31]]⟩,
  ⟨[(0, 7)], 2, [4, 35], [[35, 37, 41], [4, 5, 37]]⟩,
  ⟨[], 1, [36, 39], [[35, 36, 39]]⟩,
  ⟨[(7, 8)], 1, [10, 11], [[10, 11, 36]]⟩,
  ⟨[(6, 9)], 2, [3, 7], [[3, 4, 8], [7, 8, 10]]⟩,
  ⟨[(7, 9)], 1, [38, 42], [[38, 39, 42]]⟩,
  ⟨[(6, 9)], 2, [9, 13], [[13, 14, 42], [9, 11, 14]]⟩,
  ⟨[(3, 9), (6, 10)], 2, [17, 19], [[17, 18, 21], [18, 19, 38]]⟩,
  ⟨[(6, 9)], 2, [12, 15], [[12, 13, 16], [15, 16, 19]]⟩,
  ⟨[(0, 1), (1, 8), (2, 7), (4, 9), (5, 10), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17994377, 17, 299657, 8841, 2185, 1150456457, 4362889, 33, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [19], [], [7], [], [7, 8], [], [], [], [5], [], [0], [], [], [0, 1], [], [2], [], [], [], [21], [], [15], [], [14, 15], [], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [14, 15, 16], [21, 22], [0, 1, 3, 4, 5, 6, 7, 8, 9, 10], [7, 8, 9], [12], [0, 1, 3], [0, 1, 3, 4, 5, 6], [2, 23], [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [4, 5], [14, 15, 16, 21, 22, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 23, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 20, 23, 25, 26], [19, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0390


open D0390
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0390
noncomputable def D0376seed1_0 := weave 18 Bench.D0376.init Bench.D0378.init
noncomputable def D0376seed1_1 := weave 18 Bench.D0384.init Bench.D0386.init
noncomputable def D0376seed1_2 := weave 18 Bench.D0387.init Bench.D0388.init
noncomputable def D0376seed1_3 := weave 18 Bench.D0389.init Bench.D0390.init
noncomputable def D0376seed2_0 := weave 19 D0376seed1_0 D0376seed1_1
noncomputable def D0376seed2_1 := weave 19 D0376seed1_2 D0376seed1_3
noncomputable def D0376seed3_0 := weave 20 D0376seed2_0 D0376seed2_1
theorem D0376v0 : Verified Wide12x3.dims Wide12x3.wires D0376seed3_0 0 D0376seed3_0 := start _ _ _
theorem D0376ck8 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 8 D0376seed3_0 = true := by decide +kernel
theorem D0376v8 : Verified Wide12x3.dims Wide12x3.wires D0376seed3_0 8 (validMask Wide12x3.dims) := chunk_verified (n:=8) Wide12x3.good Wide12x3.perm D0376v0 D0376ck8
theorem D0376split3_0 : Full Wide12x2.dims Wide12x2.wires D0376seed2_0 8 ∧ Full Wide12x2.dims Wide12x2.wires D0376seed2_1 8 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0376v8
theorem D0376split2_0 : Full Wide12x1.dims Wide12x1.wires D0376seed1_0 8 ∧ Full Wide12x1.dims Wide12x1.wires D0376seed1_1 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0376split3_0.1
theorem D0376split2_1 : Full Wide12x1.dims Wide12x1.wires D0376seed1_2 8 ∧ Full Wide12x1.dims Wide12x1.wires D0376seed1_3 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0376split3_0.2
theorem D0376split1_0 : Full gs net Bench.D0376.init 8 ∧ Full gs net Bench.D0378.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0376split2_0.1
theorem D0376split1_1 : Full gs net Bench.D0384.init 8 ∧ Full gs net Bench.D0386.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0376split2_0.2
theorem D0376split1_2 : Full gs net Bench.D0387.init 8 ∧ Full gs net Bench.D0388.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0376split2_1.1
theorem D0376split1_3 : Full gs net Bench.D0389.init 8 ∧ Full gs net Bench.D0390.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0376split2_1.2
theorem Bench.D0376.result : Certified Bench.D0376.D0376.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0376.program_ok routing D0376split1_0.1
#print axioms Bench.D0376.result
theorem Bench.D0378.result : Certified Bench.D0378.D0378.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0378.program_ok routing D0376split1_0.2
#print axioms Bench.D0378.result
theorem Bench.D0384.result : Certified Bench.D0384.D0384.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0384.program_ok routing D0376split1_1.1
#print axioms Bench.D0384.result
theorem Bench.D0386.result : Certified Bench.D0386.D0386.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0386.program_ok routing D0376split1_1.2
#print axioms Bench.D0386.result
theorem Bench.D0387.result : Certified Bench.D0387.D0387.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0387.program_ok routing D0376split1_2.1
#print axioms Bench.D0387.result
theorem Bench.D0388.result : Certified Bench.D0388.D0388.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0388.program_ok routing D0376split1_2.2
#print axioms Bench.D0388.result
theorem Bench.D0389.result : Certified Bench.D0389.D0389.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0389.program_ok routing D0376split1_3.1
#print axioms Bench.D0389.result
theorem Bench.D0390.result : Certified Bench.D0390.D0390.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0390.program_ok routing D0376split1_3.2
#print axioms Bench.D0390.result
