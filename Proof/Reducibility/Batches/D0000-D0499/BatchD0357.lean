import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0357
namespace D0357
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 16), (1, 20), (2, 3), (2, 16), (2, 19), (3, 4), (3, 18), (3, 19), (4, 5), (4, 18), (5, 6), (5, 15), (5, 18), (6, 7), (6, 15), (7, 8), (7, 12), (7, 15), (7, 17), (8, 9), (8, 12), (9, 10), (9, 12), (9, 13), (9, 14), (10, 11), (10, 14), (11, 14), (11, 20), (12, 13), (12, 17), (13, 14), (13, 16), (13, 17), (14, 16), (14, 20), (15, 17), (15, 18), (16, 17), (16, 19), (16, 20), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [45, 46, 47], [[45, 46, 47]]⟩,
  ⟨[], 1, [10, 11], [[10, 11, 47]]⟩,
  ⟨[(1, 3)], 1, [42, 43], [[42, 43, 46]]⟩,
  ⟨[(1, 3)], 2, [6, 7], [[7, 8, 43], [6, 8, 11]]⟩,
  ⟨[(1, 4)], 1, [36, 37], [[36, 37, 42]]⟩,
  ⟨[(4, 5)], 1, [35, 38], [[35, 36, 38]]⟩,
  ⟨[], 1, [39, 44], [[38, 39, 44]]⟩,
  ⟨[(6, 7)], 1, [31, 32], [[31, 32, 39]]⟩,
  ⟨[(7, 8)], 1, [29, 30], [[29, 30, 31]]⟩,
  ⟨[(5, 8)], 2, [25, 27], [[27, 28, 35], [25, 28, 30]]⟩,
  ⟨[(4, 8)], 2, [26, 34], [[26, 27, 33], [33, 34, 37]]⟩,
  ⟨[(7, 9)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(6, 8)], 2, [0, 4], [[4, 5, 44], [0, 2, 5]]⟩,
  ⟨[(1, 8)], 2, [3], [[3, 4, 7]]⟩,
  ⟨[(0, 8)], 1, [40, 41], [[40, 41, 45]]⟩,
  ⟨[(7, 9)], 2, [20, 21], [[20, 22, 34], [21, 22, 40]]⟩,
  ⟨[(7, 9)], 1, [15, 16], [[15, 16, 41]]⟩,
  ⟨[(7, 10)], 2, [14, 17], [[14, 15, 18], [17, 18, 21]]⟩,
  ⟨[(6, 9), (8, 10)], 2, [19, 23], [[19, 20, 24], [23, 24, 26]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [9, 12], [[12, 13, 16], [9, 10, 13]]⟩,
  ⟨[(0, 1), (2, 3), (3, 9), (4, 10), (5, 6), (6, 8), (7, 9), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1200713, 143282761, 277500489, 37449, 17, 4346441, 1097, 265, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [12], [], [10], [], [], [], [24], [], [1], [], [], [0, 1], [], [4], [], [], [4, 5], [], [], [2], [], [2, 3], [], [], [], [17], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 14], [7], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 22, 23, 24, 25, 26, 27], [2, 3, 7, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27], [4, 5, 8], [0, 1, 6], [0, 1, 4, 5, 6, 8, 9, 10, 23, 24, 25, 26, 27], [10, 23], [11, 12], [0, 1, 4, 5, 6, 8, 9], [0, 1, 4, 5, 6, 8, 9, 24, 26, 27], [24, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0357


open D0357
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0357
namespace Bench.D0359
namespace D0359
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 15), (1, 20), (2, 3), (2, 15), (3, 4), (3, 15), (3, 16), (4, 5), (4, 13), (4, 16), (5, 6), (5, 13), (6, 7), (6, 12), (6, 13), (7, 8), (7, 12), (8, 9), (8, 12), (8, 14), (8, 19), (9, 10), (9, 19), (10, 11), (10, 17), (10, 18), (10, 19), (11, 18), (11, 20), (12, 13), (12, 14), (13, 14), (13, 16), (14, 16), (14, 19), (15, 16), (15, 17), (15, 18), (15, 20), (16, 17), (16, 19), (17, 18), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [40, 41, 45], [[40, 41, 45]]⟩,
  ⟨[(0, 2)], 1, [39, 43], [[39, 40, 43]]⟩,
  ⟨[(0, 3)], 1, [28, 29], [[28, 29, 45]]⟩,
  ⟨[(0, 4)], 2, [30, 44], [[28, 30, 46], [43, 44, 46]]⟩,
  ⟨[(3, 4)], 1, [25, 26], [[25, 26, 30]]⟩,
  ⟨[], 1, [21, 24], [[21, 24, 26]]⟩,
  ⟨[(3, 5)], 2, [23, 37], [[23, 24, 38], [37, 38, 44]]⟩,
  ⟨[(1, 6)], 1, [42, 47], [[41, 42, 47]]⟩,
  ⟨[(0, 6)], 2, [27, 32], [[31, 32, 47], [27, 29, 31]]⟩,
  ⟨[(5, 7)], 1, [22, 34], [[22, 23, 34]]⟩,
  ⟨[(1, 7)], 2, [33, 36], [[33, 34, 35], [35, 36, 37]]⟩,
  ⟨[(5, 8)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(0, 7)], 2, [0, 4], [[4, 5, 42], [0, 2, 5]]⟩,
  ⟨[(0, 8)], 1, [17, 18], [[17, 18, 33]]⟩,
  ⟨[(1, 9)], 2, [16, 19], [[16, 17, 20], [19, 20, 22]]⟩,
  ⟨[(5, 9)], 1, [12, 13], [[12, 13, 36]]⟩,
  ⟨[(2, 9)], 2, [8, 9], [[8, 10, 13], [9, 10, 39]]⟩,
  ⟨[(1, 9), (2, 10)], 2, [11, 14], [[11, 12, 15], [14, 15, 18]]⟩,
  ⟨[(0, 9), (2, 10)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 7), (1, 9), (2, 10), (3, 9), (4, 7), (5, 10), (6, 8), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[149833, 4425, 8997193, 17, 1097, 304695625, 573131081, 17385801, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [11], [], [0], [], [0, 1], [], [], [], [4], [], [2], [], [], [2, 3], [], [7], [], [7, 8], [], [], [], [21], [], [], [], [21, 22], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 9], [7, 8, 15], [2, 3, 7, 8, 9, 13, 15], [4, 6], [2, 3, 4, 6, 7, 8, 9, 13, 14, 15], [19], [0, 1, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 19, 20, 21, 22, 23, 24, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27], [10, 11], [2, 3, 4, 6, 7, 8, 9, 13, 14, 15, 19, 20, 21, 22, 23, 24], [2, 3, 4, 6, 7, 8, 9, 13, 14, 15, 19, 20], [25], [21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0359


open D0359
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0359
namespace Bench.D0362
namespace D0362
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 13), (1, 17), (1, 20), (2, 3), (2, 13), (3, 4), (3, 13), (3, 16), (4, 5), (4, 15), (4, 16), (5, 6), (5, 15), (6, 7), (6, 14), (6, 15), (7, 8), (7, 14), (7, 19), (8, 9), (8, 18), (8, 19), (9, 10), (9, 18), (10, 11), (10, 12), (10, 18), (11, 12), (11, 20), (12, 17), (12, 18), (12, 19), (12, 20), (13, 14), (13, 16), (13, 17), (13, 19), (14, 15), (14, 16), (14, 19), (15, 16), (17, 19), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 36, 46], [[33, 36, 46]]⟩,
  ⟨[(1, 2)], 1, [31, 32], [[31, 32, 36]]⟩,
  ⟨[(2, 3)], 1, [28, 29], [[28, 29, 31]]⟩,
  ⟨[], 1, [30, 34], [[29, 30, 34]]⟩,
  ⟨[(0, 4)], 2, [45, 47], [[33, 35, 45], [34, 35, 47]]⟩,
  ⟨[(1, 5)], 1, [5, 6], [[5, 6, 46]]⟩,
  ⟨[(4, 6)], 2, [4, 40], [[4, 5, 39], [39, 40, 45]]⟩,
  ⟨[(2, 6)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(4, 5)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(1, 5)], 1, [24, 25], [[24, 25, 47]]⟩,
  ⟨[], 1, [20, 22], [[20, 22, 25]]⟩,
  ⟨[(2, 6)], 2, [21, 37], [[37, 40, 43], [21, 22, 43]]⟩,
  ⟨[], 1, [38, 42], [[37, 38, 42]]⟩,
  ⟨[(6, 8)], 1, [17, 18], [[17, 18, 21]]⟩,
  ⟨[(6, 8)], 2, [19, 44], [[41, 42, 44], [18, 19, 41]]⟩,
  ⟨[(4, 9)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(7, 9)], 2, [7, 11], [[10, 11, 38], [7, 8, 10]]⟩,
  ⟨[(4, 9)], 2, [9, 13], [[13, 14, 44], [9, 11, 14]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [23, 26], [[23, 24, 27], [26, 27, 30]]⟩,
  ⟨[(5, 9), (8, 10)], 2, [12, 15], [[15, 16, 19], [12, 13, 16]]⟩,
  ⟨[(0, 1), (1, 7), (2, 4), (3, 7), (4, 9), (5, 10), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[613585545, 17, 299657, 8841, 2185, 33, 17994377, 4362889, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [17], [], [8], [], [7, 8], [], [], [], [5], [], [1], [], [], [0, 1], [], [11], [], [], [], [15], [], [2], [], [], [2, 3], [25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 22, 23, 24], [2, 3, 24], [2, 3, 15, 16, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 27], [0, 1, 4, 5, 6, 7, 8, 9, 10, 12], [6, 7, 8], [19], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [0, 1, 10], [0, 1, 4, 5, 9, 10], [11, 14], [4, 5], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20], [17, 21], [15, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0362


open D0362
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0362
namespace Bench.D0364
namespace D0364
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 12), (1, 20), (2, 3), (2, 12), (2, 18), (2, 19), (3, 4), (3, 14), (3, 18), (4, 5), (4, 14), (5, 6), (5, 14), (5, 16), (6, 7), (6, 16), (7, 8), (7, 13), (7, 16), (7, 17), (8, 9), (8, 13), (9, 10), (9, 13), (9, 15), (10, 11), (10, 15), (11, 15), (11, 20), (12, 15), (12, 19), (12, 20), (13, 15), (13, 17), (13, 18), (13, 19), (14, 16), (14, 17), (14, 18), (15, 19), (15, 20), (16, 17), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 5, 35], [[4, 5, 35]]⟩,
  ⟨[(0, 2)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(0, 3)], 1, [33, 44], [[33, 35, 44]]⟩,
  ⟨[(0, 4)], 2, [9, 43], [[33, 34, 43], [7, 9, 34]]⟩,
  ⟨[(0, 4)], 1, [31, 32], [[31, 32, 44]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(1, 4)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(1, 4)], 1, [29, 30], [[29, 30, 31]]⟩,
  ⟨[], 1, [26, 28], [[26, 28, 30]]⟩,
  ⟨[(0, 5)], 2, [27, 39], [[27, 28, 36], [36, 39, 43]]⟩,
  ⟨[(3, 5)], 2, [8, 38], [[38, 39, 47], [8, 9, 47]]⟩,
  ⟨[], 1, [37, 46], [[37, 38, 46]]⟩,
  ⟨[], 1, [41, 42], [[41, 42, 46]]⟩,
  ⟨[(5, 7)], 2, [6, 11], [[6, 8, 12], [11, 12, 42]]⟩,
  ⟨[(6, 8)], 1, [21, 23], [[21, 23, 37]]⟩,
  ⟨[(3, 9)], 2, [20, 24], [[24, 25, 27], [20, 21, 25]]⟩,
  ⟨[(3, 8), (5, 9)], 2, [22, 40], [[40, 41, 45], [22, 23, 45]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 40]]⟩,
  ⟨[(8, 9)], 2, [15, 18], [[15, 17, 19], [18, 19, 22]]⟩,
  ⟨[(6, 9), (8, 10)], 2, [10, 13], [[10, 11, 14], [13, 14, 16]]⟩,
  ⟨[(0, 1), (1, 2), (2, 7), (3, 9), (4, 10), (5, 6), (6, 8), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 2401353, 2121, 286565449, 140361, 8692809, 265, 521, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [20], [], [26], [], [], [], [], [10], [], [0], [], [0, 1], [], [], [2], [], [], [2, 3], [], [], [8], [], [7, 8], [], [], [18], [18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 23, 24, 26], [24, 26], [20, 27], [7, 8, 16], [9], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 23, 24, 25, 26, 27], [2, 3, 6], [0, 1, 2, 3, 4, 5, 6, 10, 11, 12], [15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0364


open D0364
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0364
namespace Bench.D0369
namespace D0369
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (1, 2), (1, 13), (1, 19), (2, 3), (2, 19), (3, 4), (3, 16), (3, 19), (4, 5), (4, 16), (5, 6), (5, 14), (5, 16), (5, 17), (6, 7), (6, 14), (6, 20), (7, 8), (7, 18), (7, 20), (8, 9), (8, 18), (9, 10), (9, 15), (9, 18), (10, 11), (10, 12), (10, 15), (11, 12), (11, 13), (12, 13), (12, 14), (12, 15), (13, 14), (13, 17), (13, 19), (14, 15), (14, 17), (14, 20), (15, 18), (15, 20), (16, 17), (16, 19), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [18, 19, 41], [[18, 19, 41]]⟩,
  ⟨[], 1, [39, 43], [[39, 41, 43]]⟩,
  ⟨[], 1, [42, 47], [[42, 43, 47]]⟩,
  ⟨[(1, 3)], 2, [17, 21], [[21, 22, 47], [17, 19, 22]]⟩,
  ⟨[(1, 4)], 1, [26, 27], [[26, 27, 42]]⟩,
  ⟨[(4, 5)], 1, [25, 30], [[25, 26, 30]]⟩,
  ⟨[(2, 5)], 2, [29, 34], [[29, 30, 35], [34, 35, 39]]⟩,
  ⟨[(5, 6)], 1, [28, 31], [[28, 29, 31]]⟩,
  ⟨[(5, 6)], 2, [32, 36], [[33, 34, 36], [31, 32, 33]]⟩,
  ⟨[(0, 7)], 1, [13, 14], [[13, 14, 18]]⟩,
  ⟨[(0, 7)], 2, [16, 37], [[14, 16, 40], [36, 37, 40]]⟩,
  ⟨[(6, 8)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(6, 8)], 2, [5, 46], [[4, 5, 38], [37, 38, 46]]⟩,
  ⟨[(7, 8)], 2, [15, 45], [[15, 16, 44], [44, 45, 46]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 45]]⟩,
  ⟨[(8, 10)], 2, [8, 11], [[8, 9, 12], [11, 12, 15]]⟩,
  ⟨[(1, 9), (4, 10)], 2, [20, 23], [[23, 24, 27], [20, 21, 24]]⟩,
  ⟨[(7, 9), (8, 10)], 2, [3, 6], [[3, 5, 7], [6, 7, 10]]⟩,
  ⟨[(0, 6), (1, 9), (2, 10), (3, 9), (5, 6), (6, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[580004169, 4, 18761, 76687689, 585, 67913, 2238793, 33, 534857],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [11], [], [], [0], [], [], [0, 1], [], [4], [], [], [4, 5], [], [], [15], [], [], [], [24], [], [3], [], [], [2, 3], [], [], [21], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27], [19, 21], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11], [9, 11], [2, 3, 15, 22, 23, 24, 25, 26, 27], [13], [15, 27], [2, 3, 22], [2, 3, 22, 23, 24, 25], [4, 5, 7], [0, 1, 6], [0, 1, 4, 5, 6, 7, 8], [23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0369


open D0369
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0369
namespace Bench.D0371
namespace D0371
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 15), (1, 16), (1, 20), (2, 3), (2, 16), (3, 4), (3, 16), (3, 18), (4, 5), (4, 14), (4, 18), (5, 6), (5, 14), (6, 7), (6, 14), (6, 19), (7, 8), (7, 19), (8, 9), (8, 12), (8, 13), (8, 19), (9, 10), (9, 13), (10, 11), (10, 13), (10, 17), (11, 17), (11, 20), (12, 13), (12, 14), (12, 15), (12, 17), (12, 19), (12, 20), (13, 17), (14, 15), (14, 18), (14, 19), (15, 16), (15, 18), (15, 20), (16, 18), (17, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 35, 40], [[34, 35, 40]]⟩,
  ⟨[(1, 2)], 1, [38, 45], [[35, 38, 45]]⟩,
  ⟨[(1, 3)], 1, [41, 44], [[40, 41, 44]]⟩,
  ⟨[], 1, [43, 46], [[43, 44, 46]]⟩,
  ⟨[(1, 5)], 2, [5, 6], [[4, 5, 43], [4, 6, 45]]⟩,
  ⟨[(4, 5)], 1, [3, 8], [[3, 5, 8]]⟩,
  ⟨[(1, 5)], 2, [7, 11], [[7, 8, 10], [10, 11, 46]]⟩,
  ⟨[(2, 6)], 1, [36, 47], [[36, 38, 47]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 47]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(4, 7)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(6, 7)], 1, [33, 39], [[33, 36, 39]]⟩,
  ⟨[(4, 7)], 2, [28, 29], [[28, 30, 31], [29, 30, 39]]⟩,
  ⟨[(2, 7), (3, 8)], 2, [9, 13], [[13, 14, 41], [9, 11, 14]]⟩,
  ⟨[(0, 8)], 1, [37, 42], [[34, 37, 42]]⟩,
  ⟨[(4, 9)], 2, [24, 25], [[23, 25, 37], [23, 24, 33]]⟩,
  ⟨[(3, 9)], 2, [22, 26], [[26, 27, 29], [22, 24, 27]]⟩,
  ⟨[(3, 9)], 1, [20, 21], [[20, 21, 25]]⟩,
  ⟨[(4, 9)], 2, [17, 18], [[17, 19, 21], [18, 19, 42]]⟩,
  ⟨[(0, 9)], 2, [12, 15], [[12, 13, 16], [15, 16, 18]]⟩,
  ⟨[(0, 6), (2, 5), (3, 7), (4, 9), (5, 10), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9605769, 17994377, 8841, 17, 33, 1146262153, 2185, 561801, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [15], [], [21], [], [19, 21], [], [], [], [11], [], [0], [], [0, 1], [], [], [2], [], [], [], [2, 4], [], [6], [], [5, 6], [], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [8], [0, 1, 2, 3, 4, 7, 9], [0, 1, 2, 3, 4, 7, 9, 10, 11, 19, 20, 21, 22, 24, 25, 27], [5, 6, 8, 13, 14], [2, 4, 7], [0, 1, 2, 3, 4, 7, 9, 10, 11, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6, 13], [10, 11, 19, 20, 21, 22, 24, 25], [10, 11], [0, 1, 3], [22], [19, 20, 21, 22, 24], [15, 23], [19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0371


open D0371
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0371
namespace Bench.D0373
namespace D0373
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 18), (2, 19), (3, 4), (3, 18), (4, 5), (4, 16), (4, 18), (5, 6), (5, 14), (5, 16), (6, 7), (6, 14), (7, 8), (7, 14), (7, 15), (8, 9), (8, 12), (8, 15), (9, 10), (9, 12), (10, 11), (10, 12), (10, 13), (10, 17), (11, 17), (11, 20), (12, 13), (12, 15), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (14, 15), (14, 16), (16, 18), (17, 18), (17, 19), (17, 20), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[], 1, [31, 45], [[31, 32, 45]]⟩,
  ⟨[], 1, [44, 47], [[44, 45, 47]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 47], [0, 2, 5]]⟩,
  ⟨[], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(0, 3)], 2, [7, 43], [[43, 44, 46], [7, 8, 46]]⟩,
  ⟨[(1, 4)], 1, [27, 30], [[27, 30, 31]]⟩,
  ⟨[(1, 4)], 2, [29, 39], [[38, 39, 43], [29, 30, 38]]⟩,
  ⟨[(4, 5)], 1, [28, 33], [[28, 29, 33]]⟩,
  ⟨[], 1, [34, 36], [[33, 34, 36]]⟩,
  ⟨[(6, 7)], 1, [23, 24], [[23, 24, 34]]⟩,
  ⟨[], 1, [19, 21], [[19, 21, 24]]⟩,
  ⟨[(6, 8)], 2, [20, 35], [[35, 36, 40], [20, 21, 40]]⟩,
  ⟨[(4, 8)], 2, [41, 42], [[37, 39, 42], [35, 37, 41]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 42]]⟩,
  ⟨[(3, 9)], 2, [6, 9], [[9, 10, 13], [6, 7, 10]]⟩,
  ⟨[(3, 9), (8, 10)], 2, [11, 15], [[15, 16, 41], [11, 12, 16]]⟩,
  ⟨[(4, 9)], 2, [14, 17], [[17, 18, 20], [14, 15, 18]]⟩,
  ⟨[(5, 9), (7, 10)], 2, [22, 25], [[25, 26, 28], [22, 23, 26]]⟩,
  ⟨[(0, 2), (1, 2), (2, 3), (3, 8), (6, 7), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9062985, 575294025, 35401, 2247241, 4681, 1112164937, 137, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [24], [], [], [22], [], [7], [], [], [6, 7], [], [], [5], [], [3], [], [2, 3], [], [], [], [13], [], [1], [], [0, 1], [], [], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 16], [13, 14], [0, 1, 2, 3, 11, 12, 13, 14, 15, 16], [0, 1, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [2, 3, 12], [4, 5], [6, 7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25], [21, 22], [23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0373


open D0373
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0373
namespace Bench.D0374
namespace D0374
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 13), (1, 15), (1, 18), (2, 3), (2, 15), (2, 20), (3, 4), (3, 20), (4, 5), (4, 16), (4, 20), (5, 6), (5, 12), (5, 16), (6, 7), (6, 12), (7, 8), (7, 12), (7, 19), (8, 9), (8, 14), (8, 19), (9, 10), (9, 14), (10, 11), (10, 14), (10, 17), (11, 17), (11, 18), (12, 13), (12, 15), (12, 16), (12, 19), (13, 15), (13, 18), (13, 19), (14, 17), (14, 19), (15, 16), (15, 20), (16, 20), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [13, 14, 44], [[13, 14, 44]]⟩,
  ⟨[], 1, [42, 43], [[42, 43, 44]]⟩,
  ⟨[], 1, [8, 9], [[8, 9, 43]]⟩,
  ⟨[(1, 3)], 2, [7, 10], [[7, 9, 11], [10, 11, 14]]⟩,
  ⟨[(0, 4)], 1, [12, 17], [[12, 13, 17]]⟩,
  ⟨[(2, 4)], 2, [16, 34], [[16, 17, 35], [34, 35, 42]]⟩,
  ⟨[(1, 5)], 1, [3, 5], [[3, 5, 8]]⟩,
  ⟨[(1, 5)], 2, [4, 33], [[4, 5, 37], [33, 34, 37]]⟩,
  ⟨[], 1, [36, 39], [[33, 36, 39]]⟩,
  ⟨[(5, 6)], 2, [6, 47], [[38, 39, 47], [4, 6, 38]]⟩,
  ⟨[(4, 7)], 1, [15, 19], [[15, 16, 19]]⟩,
  ⟨[(5, 7)], 2, [18, 22], [[21, 22, 36], [18, 19, 21]]⟩,
  ⟨[(6, 8)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(4, 8)], 2, [31, 46], [[45, 46, 47], [31, 32, 45]]⟩,
  ⟨[], 1, [40, 41], [[40, 41, 46]]⟩,
  ⟨[(6, 9)], 2, [20, 24], [[24, 25, 41], [20, 22, 25]]⟩,
  ⟨[(6, 9), (8, 10)], 2, [28, 29], [[28, 30, 31], [29, 30, 40]]⟩,
  ⟨[(8, 9)], 2, [23, 26], [[23, 24, 27], [26, 27, 29]]⟩,
  ⟨[(0, 4), (2, 3), (3, 4), (6, 7), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[70793, 17, 18125961, 33, 9353, 1150588041, 4, 4494473, 521],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [10], [], [19], [], [], [23], [], [], [23, 24], [], [], [22], [], [13], [], [12, 13], [], [], [], [5], [], [0], [], [0, 1], [], [2], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [19, 20, 21, 22, 23, 24, 25, 26, 27], [20, 22], [11, 12, 13], [17], [10, 15], [11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 3], [4, 5], [19, 23, 24, 25, 26, 27], [19, 25], [23, 24, 27], [0, 1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 3, 4, 5, 6], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0374


open D0374
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0374
noncomputable def D0357seed1_0 := weave 18 Bench.D0357.init Bench.D0359.init
noncomputable def D0357seed1_1 := weave 18 Bench.D0362.init Bench.D0364.init
noncomputable def D0357seed1_2 := weave 18 Bench.D0369.init Bench.D0371.init
noncomputable def D0357seed1_3 := weave 18 Bench.D0373.init Bench.D0374.init
noncomputable def D0357seed2_0 := weave 19 D0357seed1_0 D0357seed1_1
noncomputable def D0357seed2_1 := weave 19 D0357seed1_2 D0357seed1_3
noncomputable def D0357seed3_0 := weave 20 D0357seed2_0 D0357seed2_1
theorem D0357v0 : Verified Wide12x3.dims Wide12x3.wires D0357seed3_0 0 D0357seed3_0 := start _ _ _
theorem D0357ck8 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 8 D0357seed3_0 = true := by decide +kernel
theorem D0357v8 : Verified Wide12x3.dims Wide12x3.wires D0357seed3_0 8 (validMask Wide12x3.dims) := chunk_verified (n:=8) Wide12x3.good Wide12x3.perm D0357v0 D0357ck8
theorem D0357split3_0 : Full Wide12x2.dims Wide12x2.wires D0357seed2_0 8 ∧ Full Wide12x2.dims Wide12x2.wires D0357seed2_1 8 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0357v8
theorem D0357split2_0 : Full Wide12x1.dims Wide12x1.wires D0357seed1_0 8 ∧ Full Wide12x1.dims Wide12x1.wires D0357seed1_1 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0357split3_0.1
theorem D0357split2_1 : Full Wide12x1.dims Wide12x1.wires D0357seed1_2 8 ∧ Full Wide12x1.dims Wide12x1.wires D0357seed1_3 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0357split3_0.2
theorem D0357split1_0 : Full gs net Bench.D0357.init 8 ∧ Full gs net Bench.D0359.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0357split2_0.1
theorem D0357split1_1 : Full gs net Bench.D0362.init 8 ∧ Full gs net Bench.D0364.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0357split2_0.2
theorem D0357split1_2 : Full gs net Bench.D0369.init 8 ∧ Full gs net Bench.D0371.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0357split2_1.1
theorem D0357split1_3 : Full gs net Bench.D0373.init 8 ∧ Full gs net Bench.D0374.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0357split2_1.2
theorem Bench.D0357.result : Certified Bench.D0357.D0357.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0357.program_ok routing D0357split1_0.1
#print axioms Bench.D0357.result
theorem Bench.D0359.result : Certified Bench.D0359.D0359.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0359.program_ok routing D0357split1_0.2
#print axioms Bench.D0359.result
theorem Bench.D0362.result : Certified Bench.D0362.D0362.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0362.program_ok routing D0357split1_1.1
#print axioms Bench.D0362.result
theorem Bench.D0364.result : Certified Bench.D0364.D0364.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0364.program_ok routing D0357split1_1.2
#print axioms Bench.D0364.result
theorem Bench.D0369.result : Certified Bench.D0369.D0369.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0369.program_ok routing D0357split1_2.1
#print axioms Bench.D0369.result
theorem Bench.D0371.result : Certified Bench.D0371.D0371.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0371.program_ok routing D0357split1_2.2
#print axioms Bench.D0371.result
theorem Bench.D0373.result : Certified Bench.D0373.D0373.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0373.program_ok routing D0357split1_3.1
#print axioms Bench.D0373.result
theorem Bench.D0374.result : Certified Bench.D0374.D0374.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0374.program_ok routing D0357split1_3.2
#print axioms Bench.D0374.result
