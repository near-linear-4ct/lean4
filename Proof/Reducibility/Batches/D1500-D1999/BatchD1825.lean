import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D1825
namespace D1825
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 13), (1, 20), (2, 3), (2, 13), (2, 18), (3, 4), (3, 18), (4, 5), (4, 12), (4, 18), (5, 6), (5, 12), (6, 7), (6, 12), (6, 19), (7, 8), (7, 14), (7, 16), (7, 19), (8, 9), (8, 15), (8, 16), (9, 10), (9, 15), (9, 17), (10, 11), (10, 17), (11, 17), (11, 20), (12, 18), (12, 19), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (13, 20), (14, 16), (14, 18), (14, 19), (15, 16), (15, 17), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 40, 46], [[38, 40, 46]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 46]]⟩,
  ⟨[(0, 3)], 1, [36, 45], [[36, 38, 45]]⟩,
  ⟨[(2, 4)], 1, [29, 30], [[29, 30, 31]]⟩,
  ⟨[(2, 4)], 2, [26, 27], [[26, 28, 30], [27, 28, 45]]⟩,
  ⟨[(3, 5)], 1, [37, 44], [[36, 37, 44]]⟩,
  ⟨[(3, 5)], 2, [23, 25], [[23, 24, 27], [24, 25, 44]]⟩,
  ⟨[(0, 6)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(1, 5)], 2, [0, 4], [[4, 5, 40], [0, 2, 5]]⟩,
  ⟨[(3, 6)], 1, [35, 41], [[35, 37, 41]]⟩,
  ⟨[(0, 6)], 2, [19, 20], [[20, 21, 41], [19, 21, 25]]⟩,
  ⟨[(3, 7)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(0, 7)], 2, [8, 42], [[7, 8, 39], [35, 39, 42]]⟩,
  ⟨[(3, 7)], 2, [22, 47], [[20, 22, 43], [42, 43, 47]]⟩,
  ⟨[(7, 8)], 1, [16, 18], [[16, 18, 22]]⟩,
  ⟨[(7, 8)], 2, [17, 33], [[17, 18, 34], [33, 34, 47]]⟩,
  ⟨[(8, 9)], 1, [14, 15], [[14, 15, 17]]⟩,
  ⟨[(8, 9)], 2, [11, 13], [[11, 12, 15], [12, 13, 33]]⟩,
  ⟨[(3, 9)], 2, [6, 9], [[9, 10, 13], [6, 8, 10]]⟩,
  ⟨[(0, 5), (1, 5), (2, 9), (3, 10), (4, 10), (5, 8), (6, 7), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 17, 1133129, 17386057, 2181705, 277432905, 265, 281161, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [17], [], [12], [], [], [1], [], [], [0, 1], [], [2], [], [2, 4], [], [], [], [], [7], [], [], [14], [], [19], [], [], [22], [22, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 3], [2, 4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 23, 25], [10, 12], [16, 17], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [7, 8], [14, 20], [19, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 25, 27], [0, 1, 2, 3, 4, 5, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1825


open D1825
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1825
namespace Bench.D1826
namespace D1826
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 17), (2, 18), (3, 4), (3, 17), (4, 5), (4, 17), (4, 19), (5, 6), (5, 12), (5, 19), (6, 7), (6, 12), (7, 8), (7, 12), (7, 13), (8, 9), (8, 13), (8, 14), (8, 16), (9, 10), (9, 15), (9, 16), (10, 11), (10, 15), (11, 15), (11, 20), (12, 13), (12, 19), (13, 14), (13, 19), (14, 16), (14, 18), (14, 19), (15, 16), (15, 18), (15, 20), (16, 18), (17, 18), (17, 19), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [27, 28, 40], [[27, 28, 40]]⟩,
  ⟨[], 1, [41, 43], [[40, 41, 43]]⟩,
  ⟨[(1, 3)], 1, [22, 25], [[22, 25, 28]]⟩,
  ⟨[(1, 3)], 2, [24, 38], [[37, 38, 43], [24, 25, 37]]⟩,
  ⟨[(2, 4)], 1, [42, 47], [[41, 42, 47]]⟩,
  ⟨[(4, 5)], 1, [31, 32], [[31, 32, 42]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(4, 5)], 2, [0, 4], [[0, 2, 5], [4, 5, 47]]⟩,
  ⟨[(2, 6)], 1, [39, 46], [[38, 39, 46]]⟩,
  ⟨[(3, 7)], 2, [23, 36], [[35, 36, 39], [23, 24, 35]]⟩,
  ⟨[(3, 7)], 1, [44, 45], [[44, 45, 46]]⟩,
  ⟨[(2, 8)], 2, [3, 7], [[7, 8, 44], [3, 4, 8]]⟩,
  ⟨[(0, 7), (4, 8)], 2, [26, 29], [[26, 27, 30], [29, 30, 31]]⟩,
  ⟨[(3, 8)], 1, [33, 34], [[33, 34, 36]]⟩,
  ⟨[(6, 9)], 2, [19, 20], [[20, 21, 33], [19, 21, 23]]⟩,
  ⟨[(2, 9)], 1, [12, 13], [[12, 13, 45]]⟩,
  ⟨[(6, 9)], 2, [11, 15], [[15, 16, 34], [11, 13, 16]]⟩,
  ⟨[(2, 9)], 2, [14, 17], [[14, 15, 18], [17, 18, 20]]⟩,
  ⟨[(4, 9), (6, 10)], 2, [6, 9], [[6, 7, 10], [9, 10, 12]]⟩,
  ⟨[(0, 5), (1, 5), (2, 9), (3, 10), (4, 9), (5, 9), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[35401, 2247241, 17451593, 139086409, 34228809, 137, 17, 8777, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [18], [], [], [13], [], [0], [], [0, 1], [], [], [], [5], [], [2], [], [2, 3], [], [], [8], [], [], [], [], [25], [], [10], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27], [2, 3, 7], [4, 5], [8, 16], [2, 3, 4, 5, 7, 9], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17], [2, 3, 4, 5, 7, 8, 9, 15, 16], [25, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 23, 24], [12, 13], [0, 1, 6], [0, 1, 6, 12, 13, 14], [18, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1826


open D1826
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1826
namespace Bench.D1827
namespace D1827
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 18), (2, 19), (3, 4), (3, 18), (4, 5), (4, 15), (4, 18), (5, 6), (5, 15), (5, 16), (6, 7), (6, 16), (7, 8), (7, 14), (7, 16), (8, 9), (8, 14), (9, 10), (9, 13), (9, 14), (10, 11), (10, 12), (10, 13), (10, 17), (11, 17), (11, 20), (12, 13), (12, 15), (12, 16), (12, 17), (13, 14), (13, 16), (14, 16), (15, 16), (15, 17), (15, 18), (15, 19), (15, 20), (17, 20), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [28, 29, 33], [[28, 29, 33]]⟩,
  ⟨[(0, 2)], 1, [30, 36], [[28, 30, 36]]⟩,
  ⟨[], 1, [34, 41], [[34, 36, 41]]⟩,
  ⟨[(0, 4)], 2, [38, 40], [[34, 35, 40], [33, 35, 38]]⟩,
  ⟨[(3, 4)], 1, [37, 39], [[37, 38, 39]]⟩,
  ⟨[(1, 5)], 2, [24, 26], [[25, 26, 37], [24, 25, 29]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[(1, 5)], 2, [19, 21], [[19, 20, 23], [20, 21, 39]]⟩,
  ⟨[(2, 6)], 1, [27, 31], [[27, 30, 31]]⟩,
  ⟨[(0, 6)], 2, [32, 44], [[41, 44, 45], [31, 32, 45]]⟩,
  ⟨[(6, 7)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(6, 7)], 2, [4, 43], [[4, 5, 47], [43, 44, 47]]⟩,
  ⟨[(3, 8)], 1, [15, 16], [[15, 16, 40]]⟩,
  ⟨[(8, 9)], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(3, 9)], 2, [13, 46], [[12, 13, 42], [42, 43, 46]]⟩,
  ⟨[(7, 9)], 2, [3, 7], [[3, 4, 8], [7, 8, 46]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [14, 17], [[17, 18, 21], [14, 16, 18]]⟩,
  ⟨[(7, 9), (8, 10)], 2, [6, 9], [[9, 10, 13], [6, 7, 10]]⟩,
  ⟨[(0, 6), (1, 2), (2, 9), (3, 10), (4, 10), (5, 7), (6, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[290081353, 38423113, 1198665, 4681, 68169, 1095387721, 137, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [12], [], [], [4], [], [1], [], [], [0, 1], [], [8], [], [], [3], [], [], [2, 3], [], [17], [], [], [17, 19], [], [], [21], [], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [21, 27], [2, 3, 8, 9, 17, 18, 19, 20, 21, 22, 23, 24, 27], [2, 3, 17, 18, 19, 20, 21, 22, 24, 27], [26], [17, 19, 20], [2, 3, 17, 18, 19, 20, 22], [2, 3, 18], [8, 9], [2, 3, 8, 9, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 6], [0, 1, 4, 5, 6, 7], [0, 1, 4, 5, 6, 7, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [4, 5], [10, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1827


open D1827
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1827
namespace Bench.D1829
namespace D1829
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 17), (1, 20), (2, 3), (2, 14), (2, 20), (3, 4), (3, 12), (3, 14), (4, 5), (4, 12), (4, 15), (5, 6), (5, 15), (6, 7), (6, 15), (6, 16), (7, 8), (7, 16), (7, 19), (8, 9), (8, 18), (8, 19), (9, 10), (9, 13), (9, 18), (10, 11), (10, 13), (11, 13), (11, 17), (12, 14), (12, 15), (12, 16), (12, 18), (12, 19), (13, 17), (13, 18), (14, 18), (14, 20), (15, 16), (16, 19), (17, 18), (17, 20), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [12, 14, 16], [[12, 14, 16]]⟩,
  ⟨[(1, 2)], 1, [13, 34], [[13, 14, 34]]⟩,
  ⟨[(1, 3)], 1, [15, 18], [[15, 16, 18]]⟩,
  ⟨[(1, 3)], 2, [19, 35], [[18, 19, 42], [34, 35, 42]]⟩,
  ⟨[], 1, [37, 43], [[35, 37, 43]]⟩,
  ⟨[(3, 4)], 2, [17, 22], [[21, 22, 43], [17, 19, 21]]⟩,
  ⟨[(3, 5)], 1, [36, 46], [[36, 37, 46]]⟩,
  ⟨[(3, 5)], 2, [20, 24], [[20, 22, 25], [24, 25, 46]]⟩,
  ⟨[(2, 6)], 1, [9, 10], [[9, 10, 13]]⟩,
  ⟨[(3, 6)], 2, [11, 40], [[33, 36, 40], [10, 11, 33]]⟩,
  ⟨[(6, 7)], 1, [6, 7], [[6, 7, 11]]⟩,
  ⟨[(6, 7)], 2, [8, 47], [[40, 41, 47], [7, 8, 41]]⟩,
  ⟨[(7, 8)], 1, [3, 5], [[3, 5, 8]]⟩,
  ⟨[(7, 8)], 2, [4, 44], [[4, 5, 45], [44, 45, 47]]⟩,
  ⟨[(2, 9)], 1, [23, 28], [[23, 24, 28]]⟩,
  ⟨[(2, 9)], 2, [27, 38], [[38, 39, 44], [27, 28, 39]]⟩,
  ⟨[(9, 10)], 1, [26, 30], [[26, 27, 30]]⟩,
  ⟨[(9, 10)], 2, [29, 32], [[29, 30, 31], [31, 32, 38]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(8, 10)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(0, 10), (1, 7), (2, 6), (4, 10), (5, 7), (6, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1097, 143823433, 137, 16969, 561737, 4, 17994313, 4362825, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [0], [], [], [], [10], [], [], [13], [], [16], [], [], [27], [], [25, 27], [], [], [21], [], [], [], [17], [], [], [7], [], [4], [2, 4], [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [13, 15], [16, 26], [16, 23, 24, 25, 26, 27], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [16, 20, 21, 22, 23, 24, 25, 26, 27], [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [6, 7], [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [10, 12], [23, 25, 27], [20, 21], [0, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 8], [17, 18], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1829


open D1829
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1829
namespace Bench.D1838
namespace D1838
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 15), (1, 2), (1, 14), (1, 15), (1, 16), (2, 3), (2, 13), (2, 16), (3, 4), (3, 13), (4, 5), (4, 13), (4, 19), (5, 6), (5, 19), (5, 21), (6, 7), (6, 12), (6, 21), (7, 8), (7, 12), (8, 9), (8, 12), (8, 18), (8, 20), (9, 10), (9, 17), (9, 20), (10, 11), (10, 17), (11, 15), (11, 17), (12, 18), (12, 21), (13, 16), (13, 19), (14, 15), (14, 16), (14, 19), (14, 20), (15, 17), (15, 20), (16, 19), (17, 20), (18, 19), (18, 20), (18, 21), (19, 20), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 35, 48], [[34, 35, 48]]⟩,
  ⟨[], 1, [46, 50], [[46, 48, 50]]⟩,
  ⟨[(2, 3)], 1, [47, 49], [[46, 47, 49]]⟩,
  ⟨[(0, 4)], 2, [24, 26], [[24, 25, 34], [25, 26, 47]]⟩,
  ⟨[(0, 4)], 1, [40, 41], [[40, 41, 49]]⟩,
  ⟨[], 1, [38, 43], [[38, 41, 43]]⟩,
  ⟨[], 1, [42, 45], [[42, 43, 45]]⟩,
  ⟨[(0, 6)], 2, [23, 28], [[28, 29, 45], [23, 26, 29]]⟩,
  ⟨[(0, 7)], 1, [32, 33], [[32, 33, 42]]⟩,
  ⟨[(7, 8)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(5, 7)], 2, [0, 4], [[4, 5, 38], [0, 2, 5]]⟩,
  ⟨[(4, 7)], 2, [6, 44], [[4, 6, 39], [39, 40, 44]]⟩,
  ⟨[(1, 8)], 1, [19, 20], [[19, 20, 35]]⟩,
  ⟨[(2, 8)], 2, [15, 16], [[15, 17, 20], [16, 17, 50]]⟩,
  ⟨[(1, 9)], 1, [36, 37], [[36, 37, 44]]⟩,
  ⟨[(1, 9)], 2, [12, 13], [[12, 14, 16], [13, 14, 37]]⟩,
  ⟨[(2, 9), (3, 10)], 2, [18, 21], [[18, 19, 22], [21, 22, 24]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [27, 30], [[27, 28, 31], [30, 31, 33]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [3, 8], [[3, 6, 9], [8, 9, 36]]⟩,
  ⟨[(3, 9)], 2, [7, 10], [[7, 8, 11], [10, 11, 13]]⟩,
  ⟨[(0, 4), (1, 3), (2, 9), (3, 10), (4, 9), (5, 8), (6, 9), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[562313, 265, 17, 4, 65, 279221385, 35951753, 17545, 69506185, 136329],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [17], [], [], [], [2], [], [0], [], [0, 1], [], [], [8], [], [], [], [11], [], [6], [], [6, 7], [], [], [], [], [21], [], [4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [4, 5], [6, 7, 25], [11, 13], [2, 3], [0, 1, 9], [16, 17], [14], [0, 1, 2, 3, 9, 10, 14, 15], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 9, 10], [20, 21], [6, 7, 8, 11, 12, 13, 25, 28, 29], [26], [6, 7, 11, 13, 25, 29], [6, 7, 8, 11, 12, 13, 25, 26, 27, 28, 29], [8, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1838


open D1838
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1838
namespace Bench.D1850
namespace D1850
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 22), (1, 2), (1, 13), (1, 22), (2, 3), (2, 13), (3, 4), (3, 13), (3, 16), (3, 17), (4, 5), (4, 16), (4, 20), (5, 6), (5, 20), (6, 7), (6, 19), (6, 20), (7, 8), (7, 15), (7, 17), (7, 19), (8, 9), (8, 15), (9, 10), (9, 12), (9, 15), (9, 21), (10, 11), (10, 18), (10, 21), (11, 18), (11, 22), (12, 14), (12, 15), (12, 17), (12, 21), (13, 14), (13, 17), (13, 18), (13, 22), (14, 17), (14, 18), (14, 21), (15, 17), (16, 17), (16, 19), (16, 20), (17, 19), (18, 21), (18, 22), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 37, 46], [[36, 37, 46]]⟩,
  ⟨[(0, 2)], 1, [27, 28], [[27, 28, 36]]⟩,
  ⟨[(0, 3)], 1, [21, 22], [[21, 22, 46]]⟩,
  ⟨[(0, 4)], 2, [20, 24], [[20, 21, 25], [24, 25, 28]]⟩,
  ⟨[(1, 4)], 1, [35, 43], [[35, 37, 43]]⟩,
  ⟨[(2, 5)], 2, [29, 45], [[35, 38, 45], [27, 29, 38]]⟩,
  ⟨[], 1, [44, 51], [[44, 45, 51]]⟩,
  ⟨[(4, 5)], 2, [26, 31], [[31, 32, 51], [26, 29, 32]]⟩,
  ⟨[(2, 5), (4, 6)], 2, [40, 41], [[39, 41, 44], [39, 40, 43]]⟩,
  ⟨[], 1, [42, 52], [[41, 42, 52]]⟩,
  ⟨[(6, 7)], 1, [4, 5], [[4, 5, 42]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [34], [[1, 2, 34]]⟩,
  ⟨[(6, 8)], 2, [33], [[33, 34, 52]]⟩,
  ⟨[(7, 8)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(5, 8)], 2, [6, 11], [[6, 7, 9], [9, 11, 40]]⟩,
  ⟨[(4, 8), (7, 9)], 2, [30], [[30, 31, 33]]⟩,
  ⟨[(0, 8)], 1, [23, 50], [[22, 23, 50]]⟩,
  ⟨[(7, 8)], 2, [10, 48], [[47, 48, 50], [10, 11, 47]]⟩,
  ⟨[(7, 9)], 1, [17, 18], [[17, 18, 23]]⟩,
  ⟨[(7, 9)], 2, [19, 49], [[48, 49, 53], [18, 19, 53]]⟩,
  ⟨[(8, 9)], 2, [8, 14], [[13, 14, 49], [8, 10, 13]]⟩,
  ⟨[(8, 9)], 2, [12, 15], [[15, 16, 19], [12, 14, 16]]⟩,
  ⟨[(0, 6), (1, 5), (2, 4), (3, 8), (4, 9), (5, 10), (6, 7), (7, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[152211785, 17, 34511950153, 2265417, 1097, 2121, 2232586569, 299337, 16713, 554864969, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [], [16], [], [13], [], [11, 13], [], [], [], [3], [], [], [1], [], [], [0, 1], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [6], [], [27], [], [], [27, 28], [], [], [], [22], [10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [27, 28, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 27, 28, 29, 30, 31], [25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 20, 26, 27, 28, 29, 30, 31], [11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 26, 27, 28, 29, 30, 31], [21, 22, 23, 24, 25], [24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 29], [8], [0, 1, 2, 3, 4, 5], [2, 3], [0, 1, 2, 3, 4, 5, 7, 8], [21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 5]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1850


open D1850
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1850
namespace Bench.D1851
namespace D1851
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 16), (1, 2), (1, 15), (1, 16), (1, 17), (2, 3), (2, 15), (2, 19), (3, 4), (3, 13), (3, 19), (4, 5), (4, 13), (5, 6), (5, 12), (5, 13), (5, 20), (6, 7), (6, 12), (6, 22), (7, 8), (7, 22), (8, 9), (8, 18), (8, 22), (9, 10), (9, 18), (9, 20), (9, 21), (10, 11), (10, 21), (11, 16), (11, 21), (12, 18), (12, 20), (12, 22), (13, 19), (13, 20), (14, 15), (14, 17), (14, 19), (14, 20), (14, 21), (15, 17), (15, 19), (16, 17), (16, 21), (17, 21), (18, 20), (18, 22), (19, 20), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [42, 43, 52], [[42, 43, 52]]⟩,
  ⟨[(1, 2)], 1, [44, 53], [[43, 44, 53]]⟩,
  ⟨[(2, 3)], 1, [41, 49], [[41, 44, 49]]⟩,
  ⟨[(0, 4)], 2, [45, 46], [[40, 41, 45], [40, 42, 46]]⟩,
  ⟨[(0, 4)], 1, [47, 48], [[47, 48, 49]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 48]]⟩,
  ⟨[(2, 6)], 1, [29, 30], [[29, 30, 53]]⟩,
  ⟨[(2, 6)], 2, [27, 31], [[31, 32, 34], [27, 30, 32]]⟩,
  ⟨[(5, 7)], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(4, 6)], 2, [0, 6], [[0, 2, 5], [5, 6, 47]]⟩,
  ⟨[(3, 6)], 2, [4], [[4, 6, 45]]⟩,
  ⟨[(0, 5)], 2, [3, 9], [[8, 9, 46], [3, 4, 8]]⟩,
  ⟨[(2, 6)], 1, [28, 50], [[28, 29, 50]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 50]]⟩,
  ⟨[], 1, [16, 18], [[16, 18, 36]]⟩,
  ⟨[(8, 9)], 1, [15, 20], [[15, 16, 20]]⟩,
  ⟨[(7, 9)], 2, [21, 51], [[35, 37, 51], [20, 21, 37]]⟩,
  ⟨[(1, 9), (8, 10)], 2, [17, 38], [[17, 18, 39], [38, 39, 52]]⟩,
  ⟨[(2, 9)], 2, [7, 11], [[7, 9, 12], [11, 12, 38]]⟩,
  ⟨[(6, 9), (8, 10)], 2, [24, 26], [[24, 25, 28], [25, 26, 51]]⟩,
  ⟨[(1, 9)], 2, [19, 22], [[19, 21, 23], [22, 23, 26]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [10, 13], [[13, 14, 17], [10, 11, 14]]⟩,
  ⟨[(0, 3), (1, 5), (2, 6), (3, 9), (4, 10), (5, 7), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[74889, 2185, 1099511627793, 17, 4, 65, 38315145, 521, 271497, 1095279753, 2139273],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [], [19], [], [], [17], [], [], [], [6], [], [1], [], [], [0, 1], [], [], [12], [], [], [2], [], [], [2, 3], [], [4], [2, 3, 4, 5, 10, 11, 12, 13, 14, 15], [], [], [23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [22, 23], [2, 3, 5, 10, 11, 12], [13], [11, 12], [6, 7], [0, 1, 8], [], [18, 27], [16, 17, 28], [0, 1, 6, 7, 8, 9, 16, 17, 28, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 24, 28, 30, 31], [18], [16, 17], [19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 26, 27, 28, 29, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 24, 27, 28, 29, 30, 31], [2, 3, 5, 10, 11, 12, 13, 14], [2, 3, 5], [0, 1, 6, 7, 8, 9], [2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1851


open D1851
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1851
namespace Bench.D1852
namespace D1852
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 16), (1, 2), (1, 14), (1, 16), (2, 3), (2, 14), (3, 4), (3, 14), (3, 18), (3, 20), (4, 5), (4, 20), (4, 22), (5, 6), (5, 22), (6, 7), (6, 21), (6, 22), (7, 8), (7, 18), (7, 19), (7, 21), (8, 9), (8, 19), (9, 10), (9, 15), (9, 19), (10, 11), (10, 13), (10, 15), (10, 17), (11, 16), (11, 17), (12, 13), (12, 14), (12, 15), (12, 18), (12, 19), (13, 14), (13, 15), (13, 17), (14, 16), (14, 17), (14, 18), (15, 19), (16, 17), (18, 19), (18, 20), (18, 21), (20, 21), (20, 22), (21, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [37, 39, 46], [[37, 39, 46]]⟩,
  ⟨[(0, 2)], 1, [35, 41], [[35, 37, 41]]⟩,
  ⟨[(2, 3)], 1, [36, 40], [[35, 36, 40]]⟩,
  ⟨[(1, 4)], 2, [45, 48], [[36, 38, 45], [38, 39, 48]]⟩,
  ⟨[(0, 4)], 1, [27, 28], [[27, 28, 46]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 28]]⟩,
  ⟨[(0, 5)], 2, [20, 21], [[20, 22, 25], [21, 22, 48]]⟩,
  ⟨[(1, 6)], 1, [42, 44], [[40, 42, 44]]⟩,
  ⟨[(2, 7)], 2, [31, 32], [[30, 32, 42], [30, 31, 41]]⟩,
  ⟨[(4, 7)], 2, [26], [[26, 27, 31]]⟩,
  ⟨[(2, 6)], 1, [43, 47], [[43, 44, 47]]⟩,
  ⟨[(6, 7)], 1, [4, 5], [[4, 5, 43]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [33], [[1, 2, 33]]⟩,
  ⟨[(6, 8)], 2, [34], [[33, 34, 47]]⟩,
  ⟨[(4, 7)], 2, [29], [[29, 32, 34]]⟩,
  ⟨[(1, 7)], 1, [23, 50], [[21, 23, 50]]⟩,
  ⟨[], 1, [49, 51], [[49, 50, 51]]⟩,
  ⟨[(7, 9)], 1, [17, 18], [[17, 18, 23]]⟩,
  ⟨[(7, 9)], 2, [19, 52], [[18, 19, 53], [51, 52, 53]]⟩,
  ⟨[(3, 9), (8, 10)], 2, [9, 11], [[9, 10, 45], [10, 11, 49]]⟩,
  ⟨[(8, 9)], 2, [8, 14], [[8, 11, 13], [13, 14, 52]]⟩,
  ⟨[(3, 9)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(4, 9), (8, 10)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(0, 6), (1, 9), (2, 10), (5, 8), (6, 7), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[35518583113, 1158844745, 17, 152211785, 4, 4380070217, 1097, 4362569, 2121, 299337, 16713],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [], [16], [], [1], [], [0, 1], [], [], [], [4], [], [], [2], [], [], [2, 3], [], [2, 3, 4, 5, 7, 8, 9, 10, 11, 12], [], [10], [], [23], [], [], [23, 25], [], [], [19], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [13], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 21, 23, 24, 25, 26, 27, 28, 30, 31], [19, 21, 30], [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 19, 21, 23, 24, 25, 26, 28, 30, 31], [19, 21, 23, 25, 26, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31], [19, 21], [20], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 6], [23, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 24], [7], [2, 3, 4, 5, 7, 8, 9, 11], [2, 3, 4, 5, 8, 9], [4, 5], [2, 3, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1852


open D1852
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1852
noncomputable def D1825seed1_0 := weave 18 Bench.D1825.init Bench.D1826.init
noncomputable def D1825seed1_1 := weave 18 Bench.D1827.init Bench.D1829.init
noncomputable def D1825seed1_2 := weave 18 Bench.D1838.init Bench.D1850.init
noncomputable def D1825seed1_3 := weave 18 Bench.D1851.init Bench.D1852.init
noncomputable def D1825seed2_0 := weave 19 D1825seed1_0 D1825seed1_1
noncomputable def D1825seed2_1 := weave 19 D1825seed1_2 D1825seed1_3
noncomputable def D1825seed3_0 := weave 20 D1825seed2_0 D1825seed2_1
theorem D1825v0 : Verified Wide12x3.dims Wide12x3.wires D1825seed3_0 0 D1825seed3_0 := start _ _ _
theorem D1825ck7 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 7 D1825seed3_0 = true := by decide +kernel
theorem D1825v7 : Verified Wide12x3.dims Wide12x3.wires D1825seed3_0 7 (validMask Wide12x3.dims) := chunk_verified (n:=7) Wide12x3.good Wide12x3.perm D1825v0 D1825ck7
theorem D1825split3_0 : Full Wide12x2.dims Wide12x2.wires D1825seed2_0 7 ∧ Full Wide12x2.dims Wide12x2.wires D1825seed2_1 7 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D1825v7
theorem D1825split2_0 : Full Wide12x1.dims Wide12x1.wires D1825seed1_0 7 ∧ Full Wide12x1.dims Wide12x1.wires D1825seed1_1 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1825split3_0.1
theorem D1825split2_1 : Full Wide12x1.dims Wide12x1.wires D1825seed1_2 7 ∧ Full Wide12x1.dims Wide12x1.wires D1825seed1_3 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1825split3_0.2
theorem D1825split1_0 : Full gs net Bench.D1825.init 7 ∧ Full gs net Bench.D1826.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1825split2_0.1
theorem D1825split1_1 : Full gs net Bench.D1827.init 7 ∧ Full gs net Bench.D1829.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1825split2_0.2
theorem D1825split1_2 : Full gs net Bench.D1838.init 7 ∧ Full gs net Bench.D1850.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1825split2_1.1
theorem D1825split1_3 : Full gs net Bench.D1851.init 7 ∧ Full gs net Bench.D1852.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1825split2_1.2
theorem Bench.D1825.result : Certified Bench.D1825.D1825.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1825.program_ok routing D1825split1_0.1
#print axioms Bench.D1825.result
theorem Bench.D1826.result : Certified Bench.D1826.D1826.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1826.program_ok routing D1825split1_0.2
#print axioms Bench.D1826.result
theorem Bench.D1827.result : Certified Bench.D1827.D1827.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1827.program_ok routing D1825split1_1.1
#print axioms Bench.D1827.result
theorem Bench.D1829.result : Certified Bench.D1829.D1829.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1829.program_ok routing D1825split1_1.2
#print axioms Bench.D1829.result
theorem Bench.D1838.result : Certified Bench.D1838.D1838.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1838.program_ok routing D1825split1_2.1
#print axioms Bench.D1838.result
theorem Bench.D1850.result : Certified Bench.D1850.D1850.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1850.program_ok routing D1825split1_2.2
#print axioms Bench.D1850.result
theorem Bench.D1851.result : Certified Bench.D1851.D1851.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1851.program_ok routing D1825split1_3.1
#print axioms Bench.D1851.result
theorem Bench.D1852.result : Certified Bench.D1852.D1852.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1852.program_ok routing D1825split1_3.2
#print axioms Bench.D1852.result
