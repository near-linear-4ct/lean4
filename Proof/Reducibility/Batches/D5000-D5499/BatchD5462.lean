import Wide12x2
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D5462
namespace D5462
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 16), (0, 17), (1, 2), (1, 12), (1, 16), (1, 18), (2, 3), (2, 18), (3, 4), (3, 18), (3, 19), (4, 5), (4, 19), (4, 20), (5, 6), (5, 20), (6, 7), (6, 12), (6, 14), (6, 20), (7, 8), (7, 14), (7, 15), (8, 9), (8, 15), (9, 10), (9, 13), (9, 15), (10, 11), (10, 13), (10, 17), (11, 17), (12, 13), (12, 14), (12, 16), (12, 18), (12, 19), (12, 20), (13, 14), (13, 15), (13, 16), (13, 17), (14, 15), (16, 17), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 39, 47], [[38, 39, 47]]⟩,
  ⟨[(1, 2)], 1, [19, 21], [[19, 21, 39]]⟩,
  ⟨[(0, 3)], 1, [37, 46], [[37, 38, 46]]⟩,
  ⟨[(3, 4)], 1, [5, 7], [[5, 7, 37]]⟩,
  ⟨[(2, 5)], 1, [20, 35], [[19, 20, 35]]⟩,
  ⟨[(4, 6)], 1, [6, 36], [[5, 6, 36]]⟩,
  ⟨[(4, 6)], 2, [40, 42], [[34, 35, 40], [34, 36, 42]]⟩,
  ⟨[(0, 7)], 1, [16, 17], [[16, 17, 21]]⟩,
  ⟨[(1, 7)], 2, [13, 14], [[13, 15, 17], [14, 15, 47]]⟩,
  ⟨[(3, 7)], 2, [10, 11], [[10, 12, 14], [11, 12, 46]]⟩,
  ⟨[(2, 7)], 2, [4, 8], [[8, 9, 11], [4, 7, 9]]⟩,
  ⟨[(6, 8)], 1, [41, 44], [[40, 41, 44]]⟩,
  ⟨[(5, 8)], 2, [18, 24], [[23, 24, 44], [18, 20, 23]]⟩,
  ⟨[(0, 9)], 1, [43, 45], [[42, 43, 45]]⟩,
  ⟨[(4, 9)], 2, [0, 3], [[2, 3, 45], [0, 2, 6]]⟩,
  ⟨[], 1, [33], [[1, 3, 33]]⟩,
  ⟨[(4, 9)], 2, [30, 31], [[30, 32, 33], [31, 32, 43]]⟩,
  ⟨[(5, 9)], 2, [27, 29], [[28, 29, 41], [27, 28, 31]]⟩,
  ⟨[(0, 9)], 2, [22, 25], [[25, 26, 29], [22, 24, 26]]⟩,
  ⟨[(0, 4), (1, 7), (2, 6), (3, 6), (4, 6), (5, 7), (6, 8), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[33, 306521361, 1123601, 17114385, 4, 8, 129, 4369, 34065],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [8], [], [], [14], [], [13, 14], [], [], [15], [], [], [17], [], [13, 14, 15, 16, 17, 18, 19, 24, 25, 26, 27], [], [17, 19], [], [11], [], [], [1], [], [], [0, 1], [], [3], [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27], [13, 14, 15, 16, 17, 18, 19, 23, 24, 25, 26, 27], [8, 22], [24], [13, 14, 16, 24, 25], [13, 14, 15, 16, 18, 24, 25, 27], [0, 1, 2, 10, 11, 12], [0, 1, 2], [0, 1, 2, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [10, 11], [7], [13, 14, 16], [15, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5462


open D5462
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5462
namespace Bench.D5463
namespace D5463
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 17), (2, 18), (3, 4), (3, 16), (3, 17), (4, 5), (4, 12), (4, 16), (4, 20), (5, 6), (5, 12), (6, 7), (6, 12), (6, 13), (7, 8), (7, 13), (7, 14), (8, 9), (8, 14), (9, 10), (9, 14), (9, 15), (9, 20), (10, 11), (10, 15), (11, 15), (11, 19), (12, 13), (12, 20), (13, 14), (13, 20), (14, 20), (15, 16), (15, 17), (15, 18), (15, 19), (15, 20), (16, 17), (16, 20), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [9, 10, 14], [[9, 10, 14]]⟩,
  ⟨[(1, 2)], 1, [11, 44], [[10, 11, 44]]⟩,
  ⟨[(1, 3)], 1, [15, 45], [[14, 15, 45]]⟩,
  ⟨[(1, 3)], 2, [40, 43], [[39, 40, 44], [39, 43, 45]]⟩,
  ⟨[], 0, [2, 33], [[1, 2, 33]]⟩,
  ⟨[(5, 6)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 47], [[4, 5, 47]]⟩,
  ⟨[(5, 7)], 2, [32, 41], [[41, 42, 47], [32, 33, 42]]⟩,
  ⟨[(3, 7)], 2, [46], [[40, 41, 46]]⟩,
  ⟨[(2, 6)], 2, [6, 8], [[6, 7, 11], [7, 8, 46]]⟩,
  ⟨[(4, 7)], 1, [28, 29], [[28, 29, 43]]⟩,
  ⟨[(3, 8)], 2, [26, 30], [[30, 31, 32], [26, 28, 31]]⟩,
  ⟨[(1, 8)], 1, [13, 35], [[13, 15, 35]]⟩,
  ⟨[(3, 9)], 1, [27, 38], [[27, 29, 38]]⟩,
  ⟨[(3, 9)], 2, [34, 36], [[34, 35, 37], [36, 37, 38]]⟩,
  ⟨[(4, 9), (5, 10)], 2, [3], [[3, 4, 8]]⟩,
  ⟨[(5, 9)], 1, [22, 23], [[22, 23, 36]]⟩,
  ⟨[(4, 10)], 2, [18, 19], [[18, 20, 22], [19, 20, 34]]⟩,
  ⟨[(8, 9)], 2, [12, 16], [[16, 17, 19], [12, 13, 17]]⟩,
  ⟨[(3, 9), (4, 10)], 2, [21, 24], [[21, 23, 25], [24, 25, 27]]⟩,
  ⟨[(0, 2), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6), (6, 8), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[8777, 1118793, 8720969, 287642185, 1097, 137, 17, 4, 33353],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [21], [], [], [7], [], [], [15], [], [], [27], [], [], [3], [], [2, 3], [], [], [4], [], [], [0], [], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11], [], [13], [12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27], [2, 3, 5], [11], [4, 6], [2, 3, 5, 8, 11], [2, 3, 4, 5, 6, 8, 9, 11], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 14, 24, 25, 27], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 14, 15, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 14], [15, 26], [25, 27], [7, 16], [20, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5463


open D5463
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5463
namespace Bench.D5472
namespace D5472
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 12), (1, 18), (2, 3), (2, 12), (2, 13), (3, 4), (3, 13), (4, 5), (4, 13), (4, 14), (4, 19), (5, 6), (5, 19), (6, 7), (6, 15), (6, 19), (7, 8), (7, 15), (7, 16), (8, 9), (8, 16), (9, 10), (9, 16), (9, 20), (10, 11), (10, 20), (11, 17), (11, 18), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (14, 19), (15, 16), (15, 19), (16, 17), (16, 20), (17, 18), (17, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [30, 31, 46], [[30, 31, 46]]⟩,
  ⟨[(0, 2)], 1, [32, 47], [[30, 32, 47]]⟩,
  ⟨[], 1, [44, 45], [[44, 45, 47]]⟩,
  ⟨[(0, 4)], 2, [36, 38], [[37, 38, 46], [36, 37, 44]]⟩,
  ⟨[(3, 4)], 1, [35, 42], [[35, 36, 42]]⟩,
  ⟨[(4, 5)], 1, [34, 40], [[34, 35, 40]]⟩,
  ⟨[(5, 6)], 1, [33, 39], [[33, 34, 39]]⟩,
  ⟨[(6, 7)], 1, [7, 8], [[7, 8, 33]]⟩,
  ⟨[(3, 8)], 2, [3, 5], [[3, 4, 7], [4, 5, 38]]⟩,
  ⟨[(1, 8)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(1, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(6, 7)], 1, [12, 13], [[12, 13, 39]]⟩,
  ⟨[(5, 7)], 2, [14, 43], [[13, 14, 41], [40, 41, 43]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 43]]⟩,
  ⟨[(7, 8)], 2, [11, 15], [[15, 16, 19], [11, 14, 16]]⟩,
  ⟨[(4, 8), (7, 9)], 2, [17, 22], [[21, 22, 42], [17, 18, 21]]⟩,
  ⟨[(3, 8), (5, 9)], 2, [6, 9], [[9, 10, 12], [6, 8, 10]]⟩,
  ⟨[(2, 9)], 1, [28, 29], [[28, 29, 32]]⟩,
  ⟨[(0, 9)], 2, [25, 26], [[25, 27, 29], [26, 27, 45]]⟩,
  ⟨[(5, 9)], 2, [20, 23], [[20, 22, 24], [23, 24, 26]]⟩,
  ⟨[(0, 6), (2, 8), (3, 8), (5, 7), (6, 8), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 265, 8777, 297545, 4360777, 1385335369, 4, 16969, 143821385],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [15], [], [17], [], [], [6], [], [5, 6], [], [], [], [10], [], [], [9, 10], [], [8], [], [], [0], [], [0, 1], [], [], [2], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 4], [17, 19], [5, 6, 14, 17, 19, 20], [5, 6, 9, 10, 11, 12, 13, 14, 17, 19, 20, 21], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 20, 21, 22, 24, 25, 26], [15, 18], [5, 6, 14], [9, 10, 11, 12, 13], [12], [7, 8], [9, 10, 11], [0, 1, 2, 3, 4, 25, 26], [0, 1, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [2, 4, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5472


open D5472
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5472
namespace Bench.D5528
namespace D5528
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (0, 18), (1, 2), (1, 13), (1, 19), (2, 3), (2, 19), (3, 4), (3, 19), (3, 20), (4, 5), (4, 15), (4, 16), (4, 20), (5, 6), (5, 16), (6, 7), (6, 12), (6, 16), (7, 8), (7, 12), (8, 9), (8, 12), (8, 17), (9, 10), (9, 17), (10, 11), (10, 17), (10, 18), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 17), (13, 18), (13, 19), (14, 15), (14, 19), (14, 20), (15, 16), (15, 20), (17, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 41], [[33, 34, 41]]⟩,
  ⟨[(0, 2)], 1, [32, 37], [[32, 33, 37]]⟩,
  ⟨[(0, 3)], 1, [43, 45], [[41, 43, 45]]⟩,
  ⟨[(0, 4)], 2, [40, 47], [[42, 43, 47], [37, 40, 42]]⟩,
  ⟨[(2, 4)], 1, [36, 38], [[32, 36, 38]]⟩,
  ⟨[], 1, [39, 46], [[38, 39, 46]]⟩,
  ⟨[(5, 6)], 1, [2, 3], [[2, 3, 39]]⟩,
  ⟨[], 1, [31], [[1, 3, 31]]⟩,
  ⟨[(5, 6)], 2, [28, 29], [[28, 30, 31], [29, 30, 46]]⟩,
  ⟨[(3, 6), (5, 7)], 2, [0, 6], [[5, 6, 40], [0, 2, 5]]⟩,
  ⟨[(0, 7)], 1, [13, 15], [[13, 15, 45]]⟩,
  ⟨[(1, 8)], 2, [14, 35], [[13, 14, 44], [34, 35, 44]]⟩,
  ⟨[(1, 7), (2, 8)], 2, [9, 10], [[9, 11, 15], [10, 11, 47]]⟩,
  ⟨[(0, 7)], 2, [4, 7], [[4, 6, 8], [7, 8, 10]]⟩,
  ⟨[(4, 8)], 1, [24, 25], [[24, 25, 36]]⟩,
  ⟨[(5, 8)], 2, [23, 26], [[26, 27, 29], [23, 25, 27]]⟩,
  ⟨[(5, 9)], 1, [21, 22], [[21, 22, 24]]⟩,
  ⟨[(2, 9)], 2, [18, 20], [[18, 19, 22], [19, 20, 35]]⟩,
  ⟨[(1, 9)], 2, [12, 16], [[12, 14, 17], [16, 17, 20]]⟩,
  ⟨[(0, 6), (1, 7), (2, 4), (3, 6), (4, 9), (5, 10), (6, 7), (7, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[594577, 4, 8590529169, 8849, 17041, 35984017, 8, 65, 2193],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [16], [], [], [8], [], [8, 9], [], [], [], [], [10], [], [0], [], [], [0, 1], [], [2], [], [2, 4], [], [], [6], [], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 23, 24, 25, 26, 27], [], [0, 1, 3, 12, 13], [0, 1, 3], [2, 4, 7], [0, 1, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 23, 24, 25, 27], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24, 25, 26, 27], [20], [15, 16], [0, 1, 3, 12, 13, 27], [0, 1, 3, 8, 9, 10, 11, 12, 13, 14, 23, 25, 27], [0, 1, 3, 10, 12, 13, 14, 25, 27], [12], [10, 14], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27], [8, 9, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5528


open D5528
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5528
noncomputable def D5462seed1_0 := weave 18 Bench.D5462.init Bench.D5463.init
noncomputable def D5462seed1_1 := weave 18 Bench.D5472.init Bench.D5528.init
noncomputable def D5462seed2_0 := weave 19 D5462seed1_0 D5462seed1_1
theorem D5462v0 : Verified Wide12x2.dims Wide12x2.wires D5462seed2_0 0 D5462seed2_0 := start _ _ _
theorem D5462ck10 : checkChunk Wide12x2.dims Wide12x2.wires (validMask Wide12x2.dims) 10 D5462seed2_0 = true := by decide +kernel
theorem D5462v10 : Verified Wide12x2.dims Wide12x2.wires D5462seed2_0 10 (validMask Wide12x2.dims) := chunk_verified (n:=10) Wide12x2.good Wide12x2.perm D5462v0 D5462ck10
theorem D5462split2_0 : Full Wide12x1.dims Wide12x1.wires D5462seed1_0 10 ∧ Full Wide12x1.dims Wide12x1.wires D5462seed1_1 10 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D5462v10
theorem D5462split1_0 : Full gs net Bench.D5462.init 10 ∧ Full gs net Bench.D5463.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5462split2_0.1
theorem D5462split1_1 : Full gs net Bench.D5472.init 10 ∧ Full gs net Bench.D5528.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5462split2_0.2
theorem Bench.D5462.result : Certified Bench.D5462.D5462.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5462.program_ok routing D5462split1_0.1
#print axioms Bench.D5462.result
theorem Bench.D5463.result : Certified Bench.D5463.D5463.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5463.program_ok routing D5462split1_0.2
#print axioms Bench.D5463.result
theorem Bench.D5472.result : Certified Bench.D5472.D5472.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5472.program_ok routing D5462split1_1.1
#print axioms Bench.D5472.result
theorem Bench.D5528.result : Certified Bench.D5528.D5528.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5528.program_ok routing D5462split1_1.2
#print axioms Bench.D5528.result
