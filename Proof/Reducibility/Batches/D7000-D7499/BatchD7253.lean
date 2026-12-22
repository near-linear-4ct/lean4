import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D7253
namespace D7253
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 12), (1, 18), (2, 3), (2, 12), (3, 4), (3, 12), (3, 17), (4, 5), (4, 17), (4, 19), (5, 6), (5, 19), (6, 7), (6, 16), (6, 19), (7, 8), (7, 15), (7, 16), (8, 9), (8, 14), (8, 15), (9, 10), (9, 13), (9, 14), (9, 20), (10, 11), (10, 20), (11, 18), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 18), (13, 20), (14, 15), (15, 16), (16, 17), (16, 19), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [40, 41, 47], [[40, 41, 47]]⟩,
  ⟨[(0, 2)], 1, [33, 38], [[33, 38, 40]]⟩,
  ⟨[(1, 3)], 1, [26, 28], [[26, 28, 41]]⟩,
  ⟨[(2, 4)], 2, [27, 34], [[33, 34, 39], [26, 27, 39]]⟩,
  ⟨[(3, 4)], 1, [22, 23], [[22, 23, 27]]⟩,
  ⟨[(3, 4)], 2, [24, 35], [[23, 24, 42], [34, 35, 42]]⟩,
  ⟨[(0, 5)], 1, [31, 32], [[31, 32, 47]]⟩,
  ⟨[(5, 6)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(1, 5)], 2, [0, 4], [[0, 2, 5], [4, 5, 38]]⟩,
  ⟨[(1, 5), (2, 6)], 2, [25, 29], [[29, 30, 32], [25, 28, 30]]⟩,
  ⟨[(4, 6)], 1, [19, 20], [[19, 20, 24]]⟩,
  ⟨[(0, 6)], 2, [21, 36], [[20, 21, 43], [35, 36, 43]]⟩,
  ⟨[(6, 7)], 1, [16, 17], [[16, 17, 21]]⟩,
  ⟨[], 1, [18, 45], [[17, 18, 45]]⟩,
  ⟨[(6, 8)], 2, [37, 46], [[36, 37, 44], [44, 45, 46]]⟩,
  ⟨[(2, 9)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(8, 9)], 2, [6, 10], [[9, 10, 37], [6, 7, 9]]⟩,
  ⟨[(2, 9)], 2, [8, 13], [[12, 13, 46], [8, 10, 12]]⟩,
  ⟨[(6, 9)], 2, [11, 14], [[11, 13, 15], [14, 15, 18]]⟩,
  ⟨[(0, 1), (1, 8), (3, 6), (4, 9), (5, 10), (6, 7), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 71911753, 8997193, 1132873, 149833, 1097, 4, 8521, 273238345],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [16], [], [6], [], [5, 6], [], [], [3], [], [], [0], [], [], [0, 1], [], [], [10], [], [], [13], [], [], [22], [], [], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [4, 5, 6], [16, 17], [22, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 20, 21, 22, 23, 24, 26], [25], [13, 20], [10, 11], [0, 1, 2, 3, 8, 9], [0, 1, 9], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7253


open D7253
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7253
namespace Bench.D7255
namespace D7255
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 12), (2, 18), (3, 4), (3, 12), (4, 5), (4, 12), (4, 13), (5, 6), (5, 13), (6, 7), (6, 13), (6, 14), (7, 8), (7, 14), (7, 15), (8, 9), (8, 15), (8, 16), (9, 10), (9, 16), (9, 17), (9, 20), (10, 11), (10, 20), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (17, 19), (17, 20), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [22, 24, 26], [[22, 24, 26]]⟩,
  ⟨[], 1, [27, 42], [[26, 27, 42]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 42]]⟩,
  ⟨[(1, 4)], 2, [23, 35], [[35, 36, 41], [23, 24, 41]]⟩,
  ⟨[(1, 4)], 1, [38, 43], [[37, 38, 43]]⟩,
  ⟨[], 1, [44, 46], [[43, 44, 46]]⟩,
  ⟨[(5, 6)], 1, [45, 47], [[44, 45, 47]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 47]]⟩,
  ⟨[(7, 8)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(5, 7)], 2, [0, 4], [[4, 5, 46], [0, 2, 5]]⟩,
  ⟨[(2, 7), (6, 8)], 2, [28], [[27, 28, 45]]⟩,
  ⟨[(5, 6)], 2, [25, 29], [[25, 28, 30], [29, 30, 32]]⟩,
  ⟨[(4, 6), (5, 7)], 2, [3, 7], [[7, 8, 38], [3, 4, 8]]⟩,
  ⟨[(3, 7)], 1, [19, 21], [[19, 21, 23]]⟩,
  ⟨[(1, 7)], 2, [20, 34], [[20, 21, 40], [34, 35, 40]]⟩,
  ⟨[(7, 8)], 1, [16, 18], [[16, 18, 20]]⟩,
  ⟨[(7, 8)], 2, [17, 33], [[33, 34, 39], [17, 18, 39]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 33]]⟩,
  ⟨[(8, 9)], 2, [11, 14], [[11, 13, 15], [14, 15, 17]]⟩,
  ⟨[(3, 9), (8, 10)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(0, 2), (1, 6), (2, 9), (3, 10), (4, 10), (5, 8), (6, 7), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 8777, 281161, 2181705, 17386057, 139020873, 17, 4, 273238601],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [17], [], [], [12], [], [1], [], [0, 1], [], [], [2], [], [2, 3], [], [], [7], [], [], [10], [], [], [27], [], [], [], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [13, 14], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 24, 25, 26, 27], [11, 12], [2, 3, 6], [7, 8], [10, 24], [26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 21, 22, 23, 24, 25, 26, 27], [15], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7255


open D7255
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7255
namespace Bench.D7257
namespace D7257
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 16), (2, 17), (3, 4), (3, 15), (3, 16), (4, 5), (4, 14), (4, 15), (5, 6), (5, 13), (5, 14), (6, 7), (6, 13), (7, 8), (7, 12), (7, 13), (8, 9), (8, 12), (9, 10), (9, 12), (9, 18), (9, 20), (10, 11), (10, 20), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (17, 19), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 36, 41], [[35, 36, 41]]⟩,
  ⟨[(0, 2)], 1, [34, 40], [[34, 35, 40]]⟩,
  ⟨[(0, 3)], 1, [10, 11], [[10, 11, 41]]⟩,
  ⟨[(0, 4)], 2, [9, 13], [[13, 14, 40], [9, 10, 14]]⟩,
  ⟨[(1, 4)], 1, [37, 42], [[36, 37, 42]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 42]]⟩,
  ⟨[], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[], 1, [5, 44], [[4, 5, 44]]⟩,
  ⟨[(4, 7)], 2, [38, 45], [[43, 44, 45], [37, 38, 43]]⟩,
  ⟨[(0, 7), (5, 8)], 2, [6], [[6, 7, 11]]⟩,
  ⟨[(4, 7)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(5, 7)], 2, [32, 46], [[31, 32, 47], [45, 46, 47]]⟩,
  ⟨[(1, 8)], 1, [12, 17], [[12, 13, 17]]⟩,
  ⟨[(2, 8)], 2, [16, 33], [[16, 17, 39], [33, 34, 39]]⟩,
  ⟨[(1, 9)], 1, [27, 28], [[27, 28, 46]]⟩,
  ⟨[(7, 9)], 2, [25, 29], [[29, 30, 32], [25, 28, 30]]⟩,
  ⟨[(0, 9), (7, 10)], 2, [26], [[26, 27, 38]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 26]]⟩,
  ⟨[(1, 9)], 2, [20, 22], [[21, 22, 33], [20, 21, 24]]⟩,
  ⟨[(8, 9)], 2, [15, 18], [[18, 19, 22], [15, 16, 19]]⟩,
  ⟨[(0, 5), (1, 6), (2, 4), (5, 9), (6, 10), (7, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2396745, 70217, 8777, 1097, 137, 17, 143954505, 4, 278172233],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [15], [], [], [20], [], [], [16], [], [], [24], [], [], [11], [], [1], [], [], [0, 1], [], [3], [], [3, 4], [], [], [], [7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [6, 7], [0, 1, 2], [0, 1, 2, 9, 10, 11], [0, 1, 2, 9, 10, 11, 23, 24, 26], [0, 1, 2, 9, 10, 11, 16, 23, 24, 25, 26, 27], [0, 1, 2, 9, 10, 11, 16, 20, 21, 22, 23, 24, 25, 26, 27], [3, 4, 5], [9, 11], [23, 24], [16, 25], [20, 21], [0, 1, 2, 3, 4, 5, 9, 10, 11, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27], [15, 19], [0, 1, 2, 3, 4, 5, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [8], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7257


open D7257
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7257
namespace Bench.D7258
namespace D7258
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (0, 20), (1, 2), (1, 13), (1, 14), (2, 3), (2, 14), (2, 17), (3, 4), (3, 17), (3, 19), (4, 5), (4, 19), (5, 6), (5, 12), (5, 15), (5, 19), (6, 7), (6, 15), (7, 8), (7, 15), (7, 16), (8, 9), (8, 16), (9, 10), (9, 16), (9, 18), (10, 11), (10, 18), (10, 20), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (12, 20), (13, 14), (13, 20), (14, 17), (15, 16), (16, 18), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [8, 9, 43], [[8, 9, 43]]⟩,
  ⟨[], 1, [34, 37], [[34, 37, 43]]⟩,
  ⟨[(1, 3)], 1, [7, 11], [[7, 9, 11]]⟩,
  ⟨[(1, 3)], 2, [12, 39], [[37, 39, 46], [11, 12, 46]]⟩,
  ⟨[], 1, [16, 18], [[16, 18, 39]]⟩,
  ⟨[(3, 4)], 2, [10, 13], [[10, 12, 14], [13, 14, 18]]⟩,
  ⟨[(2, 5)], 1, [33, 41], [[33, 34, 41]]⟩,
  ⟨[(0, 5)], 2, [4, 5], [[4, 6, 8], [5, 6, 41]]⟩,
  ⟨[(0, 6)], 1, [40, 42], [[33, 40, 42]]⟩,
  ⟨[(0, 6)], 2, [0, 3], [[0, 2, 5], [2, 3, 42]]⟩,
  ⟨[(3, 7)], 1, [17, 35], [[16, 17, 35]]⟩,
  ⟨[], 1, [36, 44], [[35, 36, 44]]⟩,
  ⟨[(0, 9)], 2, [45, 47], [[36, 38, 45], [38, 40, 47]]⟩,
  ⟨[(3, 9)], 1, [32], [[1, 3, 32]]⟩,
  ⟨[(3, 8)], 2, [29, 30], [[30, 31, 47], [29, 31, 32]]⟩,
  ⟨[(3, 8)], 2, [26, 27], [[26, 28, 30], [27, 28, 45]]⟩,
  ⟨[(7, 9)], 1, [15, 20], [[15, 17, 20]]⟩,
  ⟨[(0, 9)], 2, [19, 23], [[19, 20, 22], [22, 23, 44]]⟩,
  ⟨[(7, 9)], 2, [21, 24], [[21, 23, 25], [24, 25, 27]]⟩,
  ⟨[(0, 6), (1, 5), (2, 5), (3, 4), (4, 5), (5, 6), (6, 7), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[74897, 4, 65, 140433, 8955025, 529, 287876241, 4241, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [14], [], [], [17], [], [], [25], [], [], [20], [], [], [], [20, 21], [], [4], [], [2, 4], [], [], [0], [], [0, 1], [], [], [5], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [17, 20, 21, 22, 23, 24, 25, 26, 27], [13], [2, 3, 4, 12, 13], [20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 6, 10, 12, 13], [20, 21, 22], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [14, 18], [15], [17, 27], [2, 3, 4], [0, 1, 6], [24, 25], [0, 1, 2, 3, 4, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7258


open D7258
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7258
namespace Bench.D7259
namespace D7259
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 12), (1, 18), (2, 3), (2, 12), (3, 4), (3, 12), (3, 17), (4, 5), (4, 17), (5, 6), (5, 17), (5, 19), (6, 7), (6, 19), (7, 8), (7, 15), (7, 16), (7, 19), (8, 9), (8, 14), (8, 15), (9, 10), (9, 13), (9, 14), (9, 20), (10, 11), (10, 20), (11, 18), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 18), (13, 20), (14, 15), (15, 16), (16, 17), (16, 19), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 38], [[4, 5, 38]]⟩,
  ⟨[], 1, [33, 40], [[33, 38, 40]]⟩,
  ⟨[(0, 3)], 2, [32, 41], [[40, 41, 47], [31, 32, 47]]⟩,
  ⟨[(3, 4)], 1, [29, 30], [[29, 30, 32]]⟩,
  ⟨[(3, 4)], 2, [25, 26], [[25, 28, 30], [26, 28, 41]]⟩,
  ⟨[(0, 4)], 2, [27, 34], [[26, 27, 39], [33, 34, 39]]⟩,
  ⟨[(4, 5)], 1, [22, 23], [[22, 23, 27]]⟩,
  ⟨[(4, 5)], 2, [24, 35], [[23, 24, 42], [34, 35, 42]]⟩,
  ⟨[(5, 6)], 1, [18, 19], [[18, 19, 24]]⟩,
  ⟨[(5, 6)], 2, [20, 36], [[19, 20, 43], [35, 36, 43]]⟩,
  ⟨[(6, 7)], 1, [21, 45], [[20, 21, 45]]⟩,
  ⟨[(6, 7)], 2, [37, 46], [[44, 45, 46], [36, 37, 44]]⟩,
  ⟨[(7, 8)], 1, [9, 10], [[9, 10, 37]]⟩,
  ⟨[(2, 9)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(6, 9)], 1, [16, 17], [[16, 17, 21]]⟩,
  ⟨[(7, 9)], 2, [13, 14], [[13, 15, 17], [14, 15, 46]]⟩,
  ⟨[(2, 9)], 2, [8, 11], [[11, 12, 14], [8, 10, 12]]⟩,
  ⟨[(0, 1), (1, 8), (2, 6), (3, 9), (4, 10), (5, 6), (6, 7), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 71641417, 8726857, 600393, 1124681, 1097, 4, 35145, 272968009],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [26], [], [6], [], [5, 6], [], [], [1], [], [0, 1], [], [], [2], [], [], [], [2, 4], [], [], [13], [], [], [16], [], [], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [19, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 6, 7], [25, 26], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 24, 25, 26], [20], [13, 14], [11], [0, 1, 2, 3, 4, 8, 10], [2, 4, 10], [0, 1, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 24, 25, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7259


open D7259
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7259
namespace Bench.D7261
namespace D7261
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 16), (0, 20), (1, 2), (1, 20), (2, 3), (2, 18), (2, 20), (3, 4), (3, 12), (3, 18), (4, 5), (4, 12), (5, 6), (5, 12), (5, 17), (6, 7), (6, 17), (7, 8), (7, 15), (7, 17), (8, 9), (8, 15), (8, 19), (9, 10), (9, 19), (10, 11), (10, 13), (10, 14), (10, 19), (11, 14), (11, 16), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 15), (13, 19), (14, 16), (15, 17), (15, 19), (16, 18), (16, 20), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [27, 29, 31], [[27, 29, 31]]⟩,
  ⟨[], 1, [32, 42], [[31, 32, 42]]⟩,
  ⟨[], 1, [34, 36], [[34, 36, 42]]⟩,
  ⟨[(1, 4)], 2, [28, 33], [[33, 34, 39], [28, 29, 39]]⟩,
  ⟨[(1, 4)], 1, [38, 45], [[36, 38, 45]]⟩,
  ⟨[(4, 5)], 1, [10, 11], [[10, 11, 38]]⟩,
  ⟨[], 1, [6, 7], [[6, 7, 11]]⟩,
  ⟨[(4, 6)], 2, [8, 46], [[7, 8, 47], [45, 46, 47]]⟩,
  ⟨[(1, 7)], 1, [35, 40], [[33, 35, 40]]⟩,
  ⟨[(3, 7)], 2, [30, 44], [[28, 30, 41], [40, 41, 44]]⟩,
  ⟨[(2, 8)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(1, 7)], 2, [3], [[2, 3, 46]]⟩,
  ⟨[(1, 7)], 1, [25, 26], [[25, 26, 30]]⟩,
  ⟨[(2, 7)], 2, [22, 23], [[23, 24, 44], [22, 24, 26]]⟩,
  ⟨[(1, 7), (6, 8)], 2, [0, 4], [[4, 5, 8], [0, 3, 5]]⟩,
  ⟨[(3, 8)], 1, [37, 43], [[35, 37, 43]]⟩,
  ⟨[(6, 8)], 2, [19, 21], [[20, 21, 43], [19, 20, 23]]⟩,
  ⟨[(5, 9)], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[(6, 9)], 2, [12, 16], [[15, 16, 37], [12, 13, 15]]⟩,
  ⟨[(5, 9)], 2, [14, 17], [[17, 18, 21], [14, 16, 18]]⟩,
  ⟨[(0, 7), (1, 3), (2, 4), (3, 6), (4, 5), (5, 9), (6, 10), (7, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1105, 306860625, 575296081, 1200721, 4, 70225, 145, 17453649, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [9], [], [], [8, 9], [], [], [20], [], [4], [], [3, 4], [], [], [1], [], [], [0, 1], [], [6], [], [], [11], [], [], [], [11, 12], [27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 15, 16, 17, 23, 24], [0, 1, 2, 3, 4, 5, 7], [8, 9, 13, 18, 19, 20, 21, 22], [2, 3, 4], [20, 21], [24], [6, 10, 11, 12, 15, 16], [11, 12, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 5], [6, 10], [8, 9, 13, 18, 19], [13], [8, 9, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7261


open D7261
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7261
namespace Bench.D7262
namespace D7262
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 12), (1, 18), (2, 3), (2, 12), (3, 4), (3, 12), (3, 13), (4, 5), (4, 13), (5, 6), (5, 13), (5, 14), (5, 19), (6, 7), (6, 19), (7, 8), (7, 15), (7, 19), (7, 20), (8, 9), (8, 20), (9, 10), (9, 16), (9, 20), (10, 11), (10, 16), (10, 17), (11, 17), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (14, 19), (15, 16), (15, 19), (15, 20), (16, 17), (16, 20), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [15, 16, 41], [[15, 16, 41]]⟩,
  ⟨[], 1, [40, 43], [[40, 41, 43]]⟩,
  ⟨[(1, 3)], 1, [13, 18], [[13, 16, 18]]⟩,
  ⟨[(1, 3)], 2, [17, 20], [[17, 18, 21], [20, 21, 43]]⟩,
  ⟨[(2, 4)], 1, [34, 35], [[34, 35, 40]]⟩,
  ⟨[(0, 5)], 2, [14, 33], [[33, 34, 39], [14, 15, 39]]⟩,
  ⟨[(0, 5)], 1, [36, 42], [[35, 36, 42]]⟩,
  ⟨[(5, 6)], 1, [37, 45], [[36, 37, 45]]⟩,
  ⟨[(6, 7)], 1, [38, 47], [[37, 38, 47]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 47]]⟩,
  ⟨[(6, 9)], 2, [28, 29], [[28, 30, 31], [29, 30, 45]]⟩,
  ⟨[(5, 9)], 1, [44, 46], [[42, 44, 46]]⟩,
  ⟨[(5, 9)], 2, [25, 27], [[25, 26, 29], [26, 27, 46]]⟩,
  ⟨[(2, 9), (5, 10)], 2, [22], [[20, 22, 44]]⟩,
  ⟨[(5, 8)], 2, [19, 23], [[19, 22, 24], [23, 24, 27]]⟩,
  ⟨[(6, 9)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(7, 8)], 2, [0, 4], [[4, 5, 38], [0, 2, 5]]⟩,
  ⟨[], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(0, 9)], 2, [6, 10], [[9, 10, 33], [6, 7, 9]]⟩,
  ⟨[(4, 9)], 2, [8, 11], [[11, 12, 14], [8, 10, 12]]⟩,
  ⟨[(0, 8), (1, 8), (2, 4), (3, 9), (4, 10), (5, 8), (6, 9), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 1097, 35145, 1190217, 76163401, 1116350793, 4, 67913, 4335945],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [6], [], [4], [], [3, 4], [], [], [1], [], [0, 1], [], [], [], [25], [], [], [23, 25], [], [], [8], [], [], [8, 9], [], [11], [], [14], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4], [0, 1, 2, 3, 4, 20, 21], [0, 1, 2, 3, 4, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 8, 9, 10, 12, 13, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6], [0, 1, 21], [23, 24, 25, 26, 27], [27], [8, 9, 10, 12, 13], [23, 24, 25], [10], [11, 15], [8, 9, 12], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7262


open D7262
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7262
namespace Bench.D7263
namespace D7263
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 16), (0, 20), (1, 2), (1, 13), (1, 16), (2, 3), (2, 13), (2, 14), (3, 4), (3, 14), (3, 18), (4, 5), (4, 18), (5, 6), (5, 12), (5, 18), (6, 7), (6, 12), (6, 15), (7, 8), (7, 15), (8, 9), (8, 15), (8, 17), (9, 10), (9, 17), (10, 11), (10, 17), (10, 19), (10, 20), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (13, 16), (14, 18), (15, 17), (16, 19), (16, 20), (17, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 39, 44], [[36, 39, 44]]⟩,
  ⟨[], 1, [45, 47], [[44, 45, 47]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 47]]⟩,
  ⟨[(1, 4)], 2, [29, 37], [[37, 39, 46], [29, 30, 46]]⟩,
  ⟨[], 1, [35, 43], [[35, 37, 43]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 43]]⟩,
  ⟨[(3, 5)], 2, [23, 26], [[23, 25, 27], [26, 27, 29]]⟩,
  ⟨[(0, 6)], 1, [33, 41], [[33, 36, 41]]⟩,
  ⟨[(2, 7)], 1, [2, 3], [[2, 3, 45]]⟩,
  ⟨[(2, 8)], 2, [0, 5], [[0, 2, 6], [5, 6, 41]]⟩,
  ⟨[(4, 8)], 1, [19, 20], [[19, 20, 35]]⟩,
  ⟨[(3, 8)], 2, [18, 21], [[18, 20, 22], [21, 22, 24]]⟩,
  ⟨[(2, 9)], 1, [32], [[1, 3, 32]]⟩,
  ⟨[(1, 8)], 2, [28], [[28, 31, 32]]⟩,
  ⟨[(6, 8)], 1, [34, 40], [[33, 34, 40]]⟩,
  ⟨[(4, 8)], 2, [4, 9], [[8, 9, 40], [4, 5, 8]]⟩,
  ⟨[(4, 9)], 1, [38, 42], [[34, 38, 42]]⟩,
  ⟨[(3, 10)], 2, [15, 17], [[15, 16, 19], [16, 17, 38]]⟩,
  ⟨[(3, 9), (4, 10)], 2, [7, 12], [[11, 12, 42], [7, 9, 11]]⟩,
  ⟨[(4, 9)], 2, [10, 13], [[13, 14, 17], [10, 12, 14]]⟩,
  ⟨[(0, 7), (1, 8), (2, 4), (3, 9), (4, 10), (5, 9), (6, 8), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[74897, 33, 529, 1090705, 4, 35955857, 4241, 1151640721, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [15], [], [8], [], [], [3], [], [], [1], [], [], [0, 1], [], [4], [], [], [12], [], [12, 13], [], [], [19], [], [19, 20], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 5, 6, 7, 8, 9], [0, 1, 2, 3, 5, 6], [4, 14], [0, 1, 2, 3, 5, 6, 7, 8, 9, 15, 16, 18], [4, 12, 13, 14, 21, 22], [0, 1, 5], [4, 12, 13, 14, 19, 20, 21, 22, 23, 24], [7, 8], [15, 16], [2, 3], [12, 13, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 27], [17], [19, 20, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7263


open D7263
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7263
noncomputable def D7253seed1_0 := weave 18 Bench.D7253.init Bench.D7255.init
noncomputable def D7253seed1_1 := weave 18 Bench.D7257.init Bench.D7258.init
noncomputable def D7253seed1_2 := weave 18 Bench.D7259.init Bench.D7261.init
noncomputable def D7253seed1_3 := weave 18 Bench.D7262.init Bench.D7263.init
noncomputable def D7253seed2_0 := weave 19 D7253seed1_0 D7253seed1_1
noncomputable def D7253seed2_1 := weave 19 D7253seed1_2 D7253seed1_3
noncomputable def D7253seed3_0 := weave 20 D7253seed2_0 D7253seed2_1
theorem D7253v0 : Verified Wide12x3.dims Wide12x3.wires D7253seed3_0 0 D7253seed3_0 := start _ _ _
theorem D7253ck8 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 8 D7253seed3_0 = true := by decide +kernel
theorem D7253v8 : Verified Wide12x3.dims Wide12x3.wires D7253seed3_0 8 (validMask Wide12x3.dims) := chunk_verified (n:=8) Wide12x3.good Wide12x3.perm D7253v0 D7253ck8
theorem D7253split3_0 : Full Wide12x2.dims Wide12x2.wires D7253seed2_0 8 ∧ Full Wide12x2.dims Wide12x2.wires D7253seed2_1 8 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D7253v8
theorem D7253split2_0 : Full Wide12x1.dims Wide12x1.wires D7253seed1_0 8 ∧ Full Wide12x1.dims Wide12x1.wires D7253seed1_1 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D7253split3_0.1
theorem D7253split2_1 : Full Wide12x1.dims Wide12x1.wires D7253seed1_2 8 ∧ Full Wide12x1.dims Wide12x1.wires D7253seed1_3 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D7253split3_0.2
theorem D7253split1_0 : Full gs net Bench.D7253.init 8 ∧ Full gs net Bench.D7255.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D7253split2_0.1
theorem D7253split1_1 : Full gs net Bench.D7257.init 8 ∧ Full gs net Bench.D7258.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D7253split2_0.2
theorem D7253split1_2 : Full gs net Bench.D7259.init 8 ∧ Full gs net Bench.D7261.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D7253split2_1.1
theorem D7253split1_3 : Full gs net Bench.D7262.init 8 ∧ Full gs net Bench.D7263.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D7253split2_1.2
theorem Bench.D7253.result : Certified Bench.D7253.D7253.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7253.program_ok routing D7253split1_0.1
#print axioms Bench.D7253.result
theorem Bench.D7255.result : Certified Bench.D7255.D7255.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7255.program_ok routing D7253split1_0.2
#print axioms Bench.D7255.result
theorem Bench.D7257.result : Certified Bench.D7257.D7257.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7257.program_ok routing D7253split1_1.1
#print axioms Bench.D7257.result
theorem Bench.D7258.result : Certified Bench.D7258.D7258.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7258.program_ok routing D7253split1_1.2
#print axioms Bench.D7258.result
theorem Bench.D7259.result : Certified Bench.D7259.D7259.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7259.program_ok routing D7253split1_2.1
#print axioms Bench.D7259.result
theorem Bench.D7261.result : Certified Bench.D7261.D7261.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7261.program_ok routing D7253split1_2.2
#print axioms Bench.D7261.result
theorem Bench.D7262.result : Certified Bench.D7262.D7262.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7262.program_ok routing D7253split1_3.1
#print axioms Bench.D7262.result
theorem Bench.D7263.result : Certified Bench.D7263.D7263.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7263.program_ok routing D7253split1_3.2
#print axioms Bench.D7263.result
