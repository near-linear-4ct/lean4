import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D5098
namespace D5098
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 16), (1, 17), (1, 19), (2, 3), (2, 15), (2, 16), (3, 4), (3, 15), (4, 5), (4, 14), (4, 15), (5, 6), (5, 13), (5, 14), (6, 7), (6, 13), (7, 8), (7, 12), (7, 13), (8, 9), (8, 12), (8, 18), (9, 10), (9, 18), (9, 20), (10, 11), (10, 20), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (17, 19), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[], 1, [5, 44], [[5, 6, 44]]⟩,
  ⟨[], 1, [43, 45], [[43, 44, 45]]⟩,
  ⟨[(0, 3)], 2, [32, 46], [[45, 46, 47], [31, 32, 47]]⟩,
  ⟨[(3, 4)], 1, [29, 30], [[29, 30, 32]]⟩,
  ⟨[(3, 4)], 2, [26, 27], [[26, 28, 30], [27, 28, 46]]⟩,
  ⟨[(0, 5)], 1, [37, 38], [[37, 38, 43]]⟩,
  ⟨[(0, 5)], 2, [23, 24], [[23, 25, 27], [24, 25, 38]]⟩,
  ⟨[(0, 5), (2, 6)], 2, [4, 36], [[4, 5, 42], [36, 37, 42]]⟩,
  ⟨[], 1, [35, 41], [[35, 36, 41]]⟩,
  ⟨[(5, 6)], 2, [3, 8], [[3, 4, 9], [8, 9, 41]]⟩,
  ⟨[], 1, [7, 11], [[7, 8, 11]]⟩,
  ⟨[], 1, [10, 14], [[10, 11, 14]]⟩,
  ⟨[(5, 8)], 2, [13, 34], [[13, 14, 40], [34, 35, 40]]⟩,
  ⟨[(2, 9)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[(2, 9)], 2, [22, 39], [[21, 22, 33], [33, 34, 39]]⟩,
  ⟨[(8, 9)], 2, [12, 16], [[16, 17, 39], [12, 13, 17]]⟩,
  ⟨[(8, 9)], 2, [15, 18], [[18, 19, 22], [15, 16, 19]]⟩,
  ⟨[(0, 1), (1, 6), (2, 7), (3, 5), (4, 8), (5, 9), (6, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2397321, 70793, 9353, 265, 17, 33, 34903177, 4, 278172809],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [26], [], [], [11], [], [10], [], [], [9, 10], [], [], [3], [], [1], [], [], [0, 1], [], [6], [], [], [16], [], [], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [19, 21], [0, 1, 4], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15], [6, 17], [2, 3], [7, 9, 10], [11, 12], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18], [25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 24, 25, 26], [16, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 24, 25, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5098


open D5098
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5098
namespace Bench.D5101
namespace D5101
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 13), (1, 14), (1, 19), (2, 3), (2, 13), (2, 18), (3, 4), (3, 18), (4, 5), (4, 17), (4, 18), (5, 6), (5, 17), (6, 7), (6, 12), (6, 17), (7, 8), (7, 12), (7, 16), (8, 9), (8, 16), (9, 10), (9, 15), (9, 16), (9, 20), (10, 11), (10, 20), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 18), (14, 15), (14, 19), (15, 16), (15, 19), (15, 20), (17, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 35, 41], [[34, 35, 41]]⟩,
  ⟨[], 1, [42, 44], [[41, 42, 44]]⟩,
  ⟨[(1, 3)], 1, [36, 43], [[35, 36, 43]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 43]]⟩,
  ⟨[(1, 5)], 2, [28, 47], [[26, 28, 45], [44, 45, 47]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 47]]⟩,
  ⟨[(5, 6)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(2, 5)], 2, [0, 5], [[5, 6, 42], [0, 2, 6]]⟩,
  ⟨[(3, 6)], 1, [21, 22], [[21, 22, 36]]⟩,
  ⟨[(1, 6)], 2, [20, 23], [[20, 22, 24], [23, 24, 27]]⟩,
  ⟨[(0, 6), (3, 7)], 2, [4, 33], [[4, 5, 39], [33, 34, 39]]⟩,
  ⟨[(1, 7)], 1, [17, 18], [[17, 18, 21]]⟩,
  ⟨[], 1, [19, 37], [[18, 19, 37]]⟩,
  ⟨[(1, 8)], 2, [40, 46], [[33, 38, 40], [37, 38, 46]]⟩,
  ⟨[(2, 8), (4, 9)], 2, [25, 29], [[29, 30, 32], [25, 28, 30]]⟩,
  ⟨[(2, 8), (6, 9)], 2, [3, 9], [[3, 4, 8], [8, 9, 40]]⟩,
  ⟨[(4, 9)], 1, [13, 14], [[13, 14, 46]]⟩,
  ⟨[(4, 9)], 2, [7, 10], [[7, 9, 11], [10, 11, 14]]⟩,
  ⟨[(1, 9), (4, 10)], 2, [12, 15], [[15, 16, 19], [12, 13, 16]]⟩,
  ⟨[(0, 5), (1, 8), (2, 8), (3, 4), (4, 9), (5, 10), (6, 7), (7, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[300169, 17, 33, 76715145, 4363401, 9353, 521, 4, 278041737],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [19], [], [5], [], [], [2], [], [], [2, 3], [], [1], [], [], [0, 1], [], [12], [], [], [15], [], [], [15, 16], [], [], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27], [7, 8], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 13, 14], [12, 15, 16, 17, 24, 25], [12, 17], [0, 1, 11], [0, 1, 2, 3, 4, 10, 11], [13], [5, 6], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 24, 25, 27], [18, 19], [15, 16, 24], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 25, 26, 27], [22], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5101


open D5101
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5101
namespace Bench.D5102
namespace D5102
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 12), (1, 17), (2, 3), (2, 12), (3, 4), (3, 12), (3, 16), (3, 19), (4, 5), (4, 19), (5, 6), (5, 18), (5, 19), (6, 7), (6, 18), (7, 8), (7, 15), (7, 18), (8, 9), (8, 14), (8, 15), (9, 10), (9, 13), (9, 14), (9, 20), (10, 11), (10, 20), (11, 17), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 17), (13, 20), (14, 15), (15, 16), (15, 18), (16, 18), (16, 19), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 36, 42], [[35, 36, 42]]⟩,
  ⟨[(1, 2)], 1, [9, 10], [[9, 10, 36]]⟩,
  ⟨[], 1, [11, 45], [[10, 11, 45]]⟩,
  ⟨[(1, 3)], 2, [43, 47], [[42, 43, 44], [44, 45, 47]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 47]]⟩,
  ⟨[(1, 4)], 2, [8, 12], [[8, 11, 13], [12, 13, 16]]⟩,
  ⟨[(3, 5)], 1, [20, 21], [[20, 21, 43]]⟩,
  ⟨[(5, 6)], 1, [19, 24], [[19, 20, 24]]⟩,
  ⟨[(0, 6)], 2, [23, 34], [[23, 24, 41], [34, 35, 41]]⟩,
  ⟨[(1, 6), (5, 7)], 2, [14, 17], [[14, 15, 18], [17, 18, 21]]⟩,
  ⟨[(5, 7)], 1, [33, 38], [[33, 34, 38]]⟩,
  ⟨[(1, 7)], 2, [22, 26], [[22, 23, 27], [26, 27, 38]]⟩,
  ⟨[(1, 8)], 1, [37, 39], [[33, 37, 39]]⟩,
  ⟨[(1, 8)], 2, [28, 46], [[39, 40, 46], [26, 28, 40]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 46]]⟩,
  ⟨[(9, 10)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(1, 9)], 2, [0, 4], [[0, 2, 5], [4, 5, 37]]⟩,
  ⟨[(1, 9), (8, 10)], 2, [25, 29], [[25, 28, 30], [29, 30, 32]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(0, 1), (1, 9), (2, 10), (3, 4), (5, 6), (7, 9), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 71979337, 9064777, 1200457, 1097, 4, 37193, 2121, 273305929],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [4], [], [1], [], [0, 1], [], [], [], [20], [], [], [20, 21], [], [14], [], [], [14, 15], [], [], [18], [], [], [11], [], [], [2], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3], [0, 1, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 26], [4, 5], [11, 12], [0, 1, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [9], [16, 18], [14, 15, 19, 20, 21, 22, 23, 24, 25], [14, 15, 19], [20, 21, 22, 24, 25], [25], [0, 1, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [20, 21, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5102


open D5102
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5102
namespace Bench.D5104
namespace D5104
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (0, 16), (1, 2), (1, 13), (2, 3), (2, 12), (2, 13), (3, 4), (3, 12), (4, 5), (4, 12), (4, 14), (5, 6), (5, 14), (5, 15), (6, 7), (6, 15), (7, 8), (7, 15), (7, 18), (8, 9), (8, 18), (8, 19), (8, 20), (9, 10), (9, 20), (10, 11), (10, 16), (10, 17), (10, 20), (11, 16), (12, 13), (12, 14), (12, 17), (12, 18), (12, 19), (13, 16), (13, 17), (14, 15), (14, 18), (15, 18), (16, 17), (17, 19), (17, 20), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 37, 44], [[35, 37, 44]]⟩,
  ⟨[(1, 2)], 1, [36, 46], [[36, 37, 46]]⟩,
  ⟨[(1, 3)], 1, [45, 47], [[44, 45, 47]]⟩,
  ⟨[(1, 3)], 2, [23, 25], [[24, 25, 47], [23, 24, 46]]⟩,
  ⟨[(1, 4)], 1, [30, 31], [[30, 31, 45]]⟩,
  ⟨[(1, 4)], 2, [22, 26], [[26, 27, 31], [22, 25, 27]]⟩,
  ⟨[(2, 5)], 1, [34, 41], [[34, 36, 41]]⟩,
  ⟨[], 1, [40, 42], [[40, 41, 42]]⟩,
  ⟨[(3, 6)], 2, [19, 20], [[20, 21, 42], [19, 21, 23]]⟩,
  ⟨[(5, 7)], 1, [12, 13], [[12, 13, 34]]⟩,
  ⟨[(3, 7)], 2, [11, 16], [[11, 13, 15], [15, 16, 40]]⟩,
  ⟨[(5, 7)], 2, [14, 17], [[14, 16, 18], [17, 18, 20]]⟩,
  ⟨[(1, 8)], 1, [29, 43], [[29, 30, 43]]⟩,
  ⟨[(0, 8)], 2, [33, 38], [[38, 39, 43], [33, 35, 39]]⟩,
  ⟨[(0, 9)], 1, [28, 32], [[28, 29, 32]]⟩,
  ⟨[], 1, [3], [[1, 3, 32]]⟩,
  ⟨[(0, 9)], 2, [2], [[2, 3, 38]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(8, 9)], 2, [4, 7], [[4, 5, 8], [7, 8, 33]]⟩,
  ⟨[(3, 9)], 2, [6, 9], [[6, 7, 10], [9, 10, 12]]⟩,
  ⟨[(0, 8), (1, 3), (2, 9), (3, 10), (4, 5), (5, 7), (6, 10), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 4, 8785, 68177, 8, 1145719377, 2247249, 17451601, 34228817],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [4], [], [], [2, 4], [], [0], [], [0, 1], [], [], [13], [], [], [11], [], [11, 12], [], [], [17], [], [], [], [21], [], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [20, 21], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4], [0, 1, 15], [0, 1, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 11, 12, 13, 14, 15, 16, 18, 19], [0, 1, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 26], [5], [0, 1, 2, 3, 4, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [13, 14], [11, 12, 13, 14, 16, 18], [11, 12, 16], [0, 1, 2, 3, 4, 5, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [20, 21, 22, 23, 25], [20, 21, 22], [17, 24], [23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5104


open D5104
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5104
namespace Bench.D5105
namespace D5105
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 12), (2, 16), (3, 4), (3, 12), (4, 5), (4, 12), (4, 17), (5, 6), (5, 17), (6, 7), (6, 17), (6, 19), (7, 8), (7, 19), (8, 9), (8, 13), (8, 14), (8, 19), (9, 10), (9, 14), (9, 15), (9, 20), (10, 11), (10, 20), (11, 18), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 17), (13, 19), (14, 15), (15, 16), (15, 18), (15, 20), (16, 18), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [32, 47], [[31, 32, 47]]⟩,
  ⟨[], 1, [43, 44], [[43, 44, 47]]⟩,
  ⟨[(2, 3)], 1, [42, 45], [[42, 43, 45]]⟩,
  ⟨[(0, 3)], 2, [0, 4], [[4, 5, 45], [0, 2, 5]]⟩,
  ⟨[(0, 4)], 1, [35, 36], [[35, 36, 42]]⟩,
  ⟨[(4, 5)], 1, [34, 41], [[34, 35, 41]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 41]]⟩,
  ⟨[(6, 7)], 1, [21, 23], [[21, 23, 26]]⟩,
  ⟨[(5, 7)], 2, [22, 33], [[22, 23, 38], [33, 34, 38]]⟩,
  ⟨[(2, 7), (6, 8)], 2, [28], [[27, 28, 44]]⟩,
  ⟨[(6, 7)], 1, [37, 39], [[33, 37, 39]]⟩,
  ⟨[(2, 7)], 2, [24, 46], [[39, 40, 46], [22, 24, 40]]⟩,
  ⟨[(0, 7), (4, 8)], 2, [3, 7], [[7, 8, 36], [3, 4, 8]]⟩,
  ⟨[(1, 7), (6, 8)], 2, [25, 29], [[25, 28, 30], [29, 30, 32]]⟩,
  ⟨[(4, 8)], 1, [17, 18], [[17, 18, 46]]⟩,
  ⟨[(0, 8)], 2, [16, 19], [[19, 20, 24], [16, 18, 20]]⟩,
  ⟨[(2, 9)], 1, [12, 13], [[12, 13, 37]]⟩,
  ⟨[(0, 9)], 2, [11, 14], [[11, 13, 15], [14, 15, 17]]⟩,
  ⟨[(0, 9), (6, 10)], 2, [6, 9], [[6, 7, 10], [9, 10, 12]]⟩,
  ⟨[(0, 3), (2, 9), (3, 10), (4, 10), (5, 6), (6, 8), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 4803145, 8997449, 136923721, 17, 8777, 4, 281161, 271141449],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [23], [], [], [11], [], [0], [], [0, 1], [], [], [2], [], [2, 3], [], [], [6], [], [], [], [5, 6], [], [18], [], [], [], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 16, 17, 18, 19, 20], [10, 11], [0, 1, 4], [16], [2, 3, 5, 6, 7, 12, 13], [5, 6, 13], [18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], [15], [22, 23], [2, 3, 7], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5105


open D5105
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5105
namespace Bench.D5107
namespace D5107
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 13), (1, 14), (1, 18), (1, 19), (2, 3), (2, 19), (3, 4), (3, 17), (3, 19), (4, 5), (4, 17), (5, 6), (5, 12), (5, 17), (6, 7), (6, 12), (7, 8), (7, 12), (7, 16), (8, 9), (8, 16), (9, 10), (9, 15), (9, 16), (9, 20), (10, 11), (10, 20), (11, 18), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 17), (13, 19), (14, 15), (14, 18), (15, 16), (15, 18), (15, 20), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [32, 47], [[31, 32, 47]]⟩,
  ⟨[], 1, [44, 45], [[44, 45, 47]]⟩,
  ⟨[(2, 3)], 1, [41, 42], [[41, 42, 44]]⟩,
  ⟨[(0, 3)], 2, [0, 5], [[0, 2, 6], [5, 6, 42]]⟩,
  ⟨[(1, 4)], 1, [29, 30], [[29, 30, 32]]⟩,
  ⟨[(2, 4)], 2, [25, 26], [[25, 28, 30], [26, 28, 45]]⟩,
  ⟨[], 1, [27, 43], [[26, 27, 43]]⟩,
  ⟨[(0, 5)], 2, [34, 36], [[34, 35, 41], [35, 36, 43]]⟩,
  ⟨[(0, 6)], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[(0, 6)], 2, [20, 21], [[20, 22, 24], [21, 22, 36]]⟩,
  ⟨[(1, 6), (5, 7)], 2, [4, 33], [[4, 5, 38], [33, 34, 38]]⟩,
  ⟨[], 1, [37, 39], [[33, 37, 39]]⟩,
  ⟨[(6, 7)], 2, [7, 46], [[39, 40, 46], [4, 7, 40]]⟩,
  ⟨[], 1, [11, 12], [[11, 12, 46]]⟩,
  ⟨[(7, 8)], 2, [3, 8], [[8, 9, 12], [3, 7, 9]]⟩,
  ⟨[(7, 9)], 1, [10, 14], [[10, 11, 14]]⟩,
  ⟨[(6, 9)], 2, [13, 16], [[16, 17, 37], [13, 14, 17]]⟩,
  ⟨[(5, 9)], 2, [15, 18], [[15, 16, 19], [18, 19, 21]]⟩,
  ⟨[(0, 3), (1, 8), (2, 7), (3, 6), (4, 5), (5, 9), (6, 10), (7, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[75017, 17, 33, 76850441, 4498697, 2313, 4, 129, 278177033],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [22], [], [], [6], [], [], [5, 6], [], [4], [], [], [3, 4], [], [0], [], [0, 1], [], [], [13], [], [], [13, 15], [], [], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [19, 21], [2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 13, 14, 15, 17, 18], [0, 1, 14], [2, 3, 4], [11], [5, 6, 7, 8, 9], [9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [22, 23], [13, 15, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24], [20], [5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5107


open D5107
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5107
namespace Bench.D5154
namespace D5154
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 17), (0, 19), (1, 2), (1, 16), (1, 17), (2, 3), (2, 16), (3, 4), (3, 15), (3, 16), (4, 5), (4, 15), (5, 6), (5, 14), (5, 15), (6, 7), (6, 13), (6, 14), (7, 8), (7, 13), (7, 18), (8, 9), (8, 18), (9, 10), (9, 18), (9, 20), (10, 11), (10, 20), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (12, 20), (13, 14), (13, 18), (14, 15), (15, 16), (16, 17), (17, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [37, 39, 46], [[37, 39, 46]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 46]]⟩,
  ⟨[(0, 3)], 1, [32, 41], [[32, 37, 41]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 41]]⟩,
  ⟨[(2, 4)], 2, [20, 23], [[20, 22, 24], [23, 24, 26]]⟩,
  ⟨[(1, 5)], 1, [38, 47], [[38, 39, 47]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 47]]⟩,
  ⟨[(6, 7)], 1, [3], [[1, 3, 30]]⟩,
  ⟨[(5, 6)], 2, [2, 36], [[36, 38, 45], [2, 3, 45]]⟩,
  ⟨[(0, 6), (5, 7)], 2, [25, 28], [[25, 27, 29], [28, 29, 31]]⟩,
  ⟨[(2, 7)], 1, [17, 18], [[17, 18, 21]]⟩,
  ⟨[(3, 7)], 2, [19, 33], [[18, 19, 40], [32, 33, 40]]⟩,
  ⟨[(5, 8)], 1, [35, 44], [[35, 36, 44]]⟩,
  ⟨[(5, 9)], 2, [42, 43], [[34, 35, 43], [33, 34, 42]]⟩,
  ⟨[(0, 8), (5, 9)], 2, [0, 5], [[5, 6, 44], [0, 2, 6]]⟩,
  ⟨[(0, 8), (7, 9)], 2, [14, 16], [[15, 16, 42], [14, 15, 19]]⟩,
  ⟨[(5, 9)], 1, [10, 11], [[10, 11, 43]]⟩,
  ⟨[(5, 10)], 2, [9, 12], [[12, 13, 16], [9, 10, 13]]⟩,
  ⟨[(5, 9), (7, 10)], 2, [4, 7], [[4, 5, 8], [7, 8, 11]]⟩,
  ⟨[(1, 9), (2, 10), (3, 5), (4, 7), (5, 8), (6, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4295250577, 283281, 37521, 1169, 33, 4, 4346513, 8, 143807121],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [8], [], [0], [], [], [0, 1], [], [3], [], [], [2, 3], [], [], [6], [], [14], [], [], [22], [], [22, 23], [], [], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27], [15, 16], [], [6, 12, 13], [2, 3, 5, 6, 10, 12, 13], [0, 1, 2, 3, 4, 5, 6, 9, 10, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [14, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18], [14, 22, 23, 24, 25, 26, 27], [6, 12], [14, 24], [2, 3, 5], [0, 1, 4], [7, 8], [18], [22, 23, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5154


open D5154
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5154
namespace Bench.D5155
namespace D5155
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 16), (1, 19), (2, 3), (2, 15), (2, 16), (3, 4), (3, 14), (3, 15), (4, 5), (4, 14), (5, 6), (5, 13), (5, 14), (6, 7), (6, 13), (7, 8), (7, 12), (7, 13), (8, 9), (8, 12), (8, 18), (9, 10), (9, 18), (10, 11), (10, 18), (10, 20), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (15, 16), (16, 17), (16, 19), (17, 18), (17, 19), (17, 20), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [27, 29, 31], [[27, 29, 31]]⟩,
  ⟨[(1, 2)], 1, [28, 46], [[28, 29, 46]]⟩,
  ⟨[], 1, [43, 45], [[43, 45, 46]]⟩,
  ⟨[(1, 3)], 2, [30, 44], [[30, 31, 47], [44, 45, 47]]⟩,
  ⟨[(1, 4)], 1, [36, 37], [[36, 37, 43]]⟩,
  ⟨[(1, 5)], 2, [35, 42], [[41, 42, 44], [35, 36, 41]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 42]]⟩,
  ⟨[(5, 6)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(4, 6)], 2, [7, 34], [[34, 35, 40], [7, 8, 40]]⟩,
  ⟨[(2, 7)], 1, [25, 26], [[25, 26, 28]]⟩,
  ⟨[(1, 7)], 2, [22, 23], [[22, 24, 26], [23, 24, 37]]⟩,
  ⟨[(3, 8)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(5, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(3, 7)], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[], 1, [21, 32], [[20, 21, 32]]⟩,
  ⟨[(2, 8)], 2, [38, 39], [[33, 34, 39], [32, 33, 38]]⟩,
  ⟨[(6, 8)], 2, [6, 10], [[6, 7, 11], [10, 11, 39]]⟩,
  ⟨[(2, 9)], 1, [17, 18], [[17, 18, 21]]⟩,
  ⟨[(6, 9)], 2, [14, 16], [[14, 15, 18], [15, 16, 38]]⟩,
  ⟨[(2, 9)], 2, [9, 12], [[12, 13, 16], [9, 10, 13]]⟩,
  ⟨[(0, 3), (1, 4), (2, 8), (3, 9), (4, 10), (5, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1200713, 37449, 1097, 137, 17, 68720677449, 17453641, 4, 575296073],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [11], [], [], [18], [], [], [5], [], [1], [], [], [0, 1], [], [2], [], [], [2, 4], [], [10], [], [], [13], [], [13, 15], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [27], [2, 4, 9], [0, 1, 2, 3, 4, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 18], [], [10, 14], [0, 1, 3], [5, 6], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 18, 21], [11, 19], [10, 14, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 16, 17, 18, 19, 20, 21], [10, 13, 14, 15, 22, 25, 26], [13, 15, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5155


open D5155
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5155
noncomputable def D5098seed1_0 := weave 18 Bench.D5098.init Bench.D5101.init
noncomputable def D5098seed1_1 := weave 18 Bench.D5102.init Bench.D5104.init
noncomputable def D5098seed1_2 := weave 18 Bench.D5105.init Bench.D5107.init
noncomputable def D5098seed1_3 := weave 18 Bench.D5154.init Bench.D5155.init
noncomputable def D5098seed2_0 := weave 19 D5098seed1_0 D5098seed1_1
noncomputable def D5098seed2_1 := weave 19 D5098seed1_2 D5098seed1_3
noncomputable def D5098seed3_0 := weave 20 D5098seed2_0 D5098seed2_1
theorem D5098v0 : Verified Wide12x3.dims Wide12x3.wires D5098seed3_0 0 D5098seed3_0 := start _ _ _
theorem D5098ck7 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 7 D5098seed3_0 = true := by decide +kernel
theorem D5098v7 : Verified Wide12x3.dims Wide12x3.wires D5098seed3_0 7 (validMask Wide12x3.dims) := chunk_verified (n:=7) Wide12x3.good Wide12x3.perm D5098v0 D5098ck7
theorem D5098split3_0 : Full Wide12x2.dims Wide12x2.wires D5098seed2_0 7 ∧ Full Wide12x2.dims Wide12x2.wires D5098seed2_1 7 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D5098v7
theorem D5098split2_0 : Full Wide12x1.dims Wide12x1.wires D5098seed1_0 7 ∧ Full Wide12x1.dims Wide12x1.wires D5098seed1_1 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D5098split3_0.1
theorem D5098split2_1 : Full Wide12x1.dims Wide12x1.wires D5098seed1_2 7 ∧ Full Wide12x1.dims Wide12x1.wires D5098seed1_3 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D5098split3_0.2
theorem D5098split1_0 : Full gs net Bench.D5098.init 7 ∧ Full gs net Bench.D5101.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5098split2_0.1
theorem D5098split1_1 : Full gs net Bench.D5102.init 7 ∧ Full gs net Bench.D5104.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5098split2_0.2
theorem D5098split1_2 : Full gs net Bench.D5105.init 7 ∧ Full gs net Bench.D5107.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5098split2_1.1
theorem D5098split1_3 : Full gs net Bench.D5154.init 7 ∧ Full gs net Bench.D5155.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5098split2_1.2
theorem Bench.D5098.result : Certified Bench.D5098.D5098.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5098.program_ok routing D5098split1_0.1
#print axioms Bench.D5098.result
theorem Bench.D5101.result : Certified Bench.D5101.D5101.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5101.program_ok routing D5098split1_0.2
#print axioms Bench.D5101.result
theorem Bench.D5102.result : Certified Bench.D5102.D5102.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5102.program_ok routing D5098split1_1.1
#print axioms Bench.D5102.result
theorem Bench.D5104.result : Certified Bench.D5104.D5104.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5104.program_ok routing D5098split1_1.2
#print axioms Bench.D5104.result
theorem Bench.D5105.result : Certified Bench.D5105.D5105.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5105.program_ok routing D5098split1_2.1
#print axioms Bench.D5105.result
theorem Bench.D5107.result : Certified Bench.D5107.D5107.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5107.program_ok routing D5098split1_2.2
#print axioms Bench.D5107.result
theorem Bench.D5154.result : Certified Bench.D5154.D5154.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5154.program_ok routing D5098split1_3.1
#print axioms Bench.D5154.result
theorem Bench.D5155.result : Certified Bench.D5155.D5155.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5155.program_ok routing D5098split1_3.2
#print axioms Bench.D5155.result
