import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D2644
namespace D2644
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 16), (1, 17), (1, 18), (2, 3), (2, 16), (3, 4), (3, 15), (3, 16), (4, 5), (4, 15), (5, 6), (5, 14), (5, 15), (6, 7), (6, 13), (6, 14), (7, 8), (7, 13), (8, 9), (8, 12), (8, 13), (9, 10), (9, 12), (9, 19), (10, 11), (10, 19), (10, 20), (11, 17), (11, 20), (12, 13), (12, 16), (12, 19), (13, 14), (13, 16), (14, 15), (14, 16), (15, 16), (16, 18), (16, 19), (17, 18), (17, 20), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [41, 42, 45], [[41, 42, 45]]⟩,
  ⟨[], 1, [46, 47], [[45, 46, 47]]⟩,
  ⟨[(0, 3)], 1, [4, 6], [[4, 6, 41]]⟩,
  ⟨[(2, 3)], 2, [5, 44], [[43, 44, 46], [5, 6, 43]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 44]]⟩,
  ⟨[(0, 4)], 2, [28, 29], [[28, 30, 32], [29, 30, 47]]⟩,
  ⟨[(1, 5)], 1, [34, 35], [[34, 35, 42]]⟩,
  ⟨[(1, 5)], 2, [25, 26], [[26, 27, 35], [25, 27, 29]]⟩,
  ⟨[(0, 6)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(3, 5)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(1, 5)], 1, [33, 37], [[33, 34, 37]]⟩,
  ⟨[(0, 6)], 2, [22, 24], [[22, 23, 26], [23, 24, 33]]⟩,
  ⟨[(0, 6)], 1, [36, 39], [[36, 37, 39]]⟩,
  ⟨[], 1, [38, 40], [[38, 39, 40]]⟩,
  ⟨[(2, 8)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(2, 8)], 2, [7, 10], [[7, 8, 11], [10, 11, 40]]⟩,
  ⟨[(7, 9)], 1, [15, 16], [[15, 16, 38]]⟩,
  ⟨[(6, 10)], 2, [14, 18], [[14, 15, 19], [18, 19, 36]]⟩,
  ⟨[(0, 9)], 2, [17, 20], [[17, 18, 21], [20, 21, 24]]⟩,
  ⟨[(6, 9), (7, 10)], 2, [9, 12], [[9, 10, 13], [12, 13, 16]]⟩,
  ⟨[(0, 1), (1, 2), (2, 8), (3, 9), (4, 10), (5, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9589385, 283273, 37513, 1161, 17, 4, 65, 139612809, 1112691337],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [15], [], [], [9], [], [], [7, 9], [], [0], [], [], [0, 1], [], [], [4], [], [2], [], [], [2, 3], [], [12], [], [], [18], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [20], [2, 3, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14], [12, 17], [4, 5], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 6], [0, 1, 6, 7, 8, 9, 10], [7, 8, 9], [25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19], [15, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 25, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 21, 25, 26, 27], [18, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2644


open D2644
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2644
namespace Bench.D2694
namespace D2694
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 17), (1, 18), (1, 20), (2, 3), (2, 13), (2, 18), (3, 4), (3, 13), (4, 5), (4, 13), (4, 16), (5, 6), (5, 16), (6, 7), (6, 12), (6, 16), (7, 8), (7, 12), (7, 15), (8, 9), (8, 15), (9, 10), (9, 15), (9, 19), (10, 11), (10, 19), (11, 19), (11, 20), (12, 15), (12, 16), (12, 19), (13, 14), (13, 16), (13, 18), (14, 16), (14, 17), (14, 18), (14, 19), (15, 19), (16, 19), (17, 18), (17, 19), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 47], [[30, 31, 47]]⟩,
  ⟨[(0, 2)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[(0, 2)], 2, [4, 45], [[45, 46, 47], [4, 6, 46]]⟩,
  ⟨[(2, 3)], 1, [5, 44], [[4, 5, 44]]⟩,
  ⟨[(2, 3)], 2, [40, 41], [[39, 41, 45], [39, 40, 44]]⟩,
  ⟨[(3, 4)], 1, [35, 37], [[35, 37, 40]]⟩,
  ⟨[(2, 4)], 2, [3, 8], [[8, 9, 37], [3, 5, 9]]⟩,
  ⟨[(2, 4), (3, 5)], 2, [36, 43], [[38, 41, 43], [35, 36, 38]]⟩,
  ⟨[(4, 5)], 1, [13, 14], [[13, 14, 36]]⟩,
  ⟨[(3, 6)], 2, [7, 10], [[10, 11, 13], [7, 8, 11]]⟩,
  ⟨[(4, 6)], 1, [33, 34], [[33, 34, 43]]⟩,
  ⟨[(6, 7)], 1, [18, 19], [[18, 19, 33]]⟩,
  ⟨[(3, 7)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(6, 8)], 1, [32, 42], [[32, 34, 42]]⟩,
  ⟨[(3, 9)], 2, [17, 22], [[17, 18, 21], [21, 22, 32]]⟩,
  ⟨[(3, 9)], 1, [26, 27], [[26, 27, 42]]⟩,
  ⟨[(1, 9)], 2, [25, 28], [[28, 29, 30], [25, 27, 29]]⟩,
  ⟨[(1, 9), (3, 10)], 2, [20, 23], [[20, 22, 24], [23, 24, 26]]⟩,
  ⟨[(1, 2), (2, 5), (3, 4), (4, 7), (5, 6), (6, 8), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[300169, 265, 34359738633, 4363401, 17545, 17, 33, 143824009, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [25], [], [], [18], [], [13], [], [12, 13], [], [], [8], [], [], [8, 9], [], [5], [], [], [0], [], [0, 1], [], [], [3], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [5, 6], [8, 9, 10], [0, 1, 4, 5, 6, 7], [], [12, 13, 14], [17, 18], [12, 13, 14, 16], [17, 18, 19, 21, 22], [17, 18, 19], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [0, 1, 4], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11], [22], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [24, 25], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2694


open D2694
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2694
namespace Bench.D2695
namespace D2695
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 14), (1, 20), (2, 3), (2, 13), (2, 14), (3, 4), (3, 13), (3, 16), (4, 5), (4, 16), (5, 6), (5, 16), (5, 19), (6, 7), (6, 12), (6, 19), (7, 8), (7, 12), (7, 15), (8, 9), (8, 15), (9, 10), (9, 15), (9, 17), (10, 11), (10, 17), (11, 17), (11, 20), (12, 15), (12, 18), (12, 19), (13, 14), (13, 16), (13, 17), (14, 17), (14, 20), (15, 17), (15, 18), (16, 17), (16, 18), (16, 19), (17, 18), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [17, 18, 21], [[17, 18, 21]]⟩,
  ⟨[], 1, [22, 32], [[21, 22, 32]]⟩,
  ⟨[], 1, [33, 41], [[32, 33, 41]]⟩,
  ⟨[(1, 4)], 2, [19, 47], [[18, 19, 34], [33, 34, 47]]⟩,
  ⟨[(3, 4)], 1, [14, 16], [[14, 16, 19]]⟩,
  ⟨[(3, 4)], 2, [15, 43], [[15, 16, 44], [43, 44, 47]]⟩,
  ⟨[(4, 5)], 1, [12, 13], [[12, 13, 15]]⟩,
  ⟨[(4, 6)], 1, [42, 45], [[42, 43, 45]]⟩,
  ⟨[(4, 7)], 1, [9, 11], [[9, 11, 13]]⟩,
  ⟨[(6, 7)], 2, [10, 37], [[36, 37, 42], [10, 11, 36]]⟩,
  ⟨[(1, 7), (4, 8)], 2, [40], [[40, 41, 45]]⟩,
  ⟨[(4, 7)], 1, [35, 38], [[35, 37, 38]]⟩,
  ⟨[(1, 8)], 2, [6, 8], [[7, 8, 35], [6, 7, 10]]⟩,
  ⟨[], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[(1, 8)], 2, [5, 46], [[4, 5, 39], [38, 39, 46]]⟩,
  ⟨[(8, 9)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(8, 9)], 2, [30], [[30, 31, 46]]⟩,
  ⟨[(4, 9)], 1, [26, 27], [[26, 27, 40]]⟩,
  ⟨[(2, 10)], 2, [20, 23], [[20, 22, 24], [23, 24, 26]]⟩,
  ⟨[(2, 9), (4, 10)], 2, [25, 28], [[25, 27, 29], [28, 29, 30]]⟩,
  ⟨[(0, 8), (2, 7), (3, 6), (4, 5), (5, 6), (6, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[283209, 137, 17, 4346441, 2121, 143807049, 8590217801, 70217, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [7], [], [], [10], [], [12], [], [], [17], [], [17, 19], [], [], [], [22], [], [27], [], [], [2], [], [2, 3], [], [], [0], [0, 1], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [26, 27], [], [22, 23], [10, 11], [12, 16], [2, 3, 4, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [7, 8], [2, 3, 4], [25, 26, 27], [2, 3, 4, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [17, 19, 20, 21, 22, 23, 24], [17, 19, 20], [2, 3, 4, 14, 25, 26, 27], [2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2695


open D2695
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2695
namespace Bench.D2696
namespace D2696
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 12), (2, 18), (3, 4), (3, 12), (3, 16), (4, 5), (4, 16), (5, 6), (5, 15), (5, 16), (6, 7), (6, 15), (7, 8), (7, 15), (7, 17), (8, 9), (8, 17), (8, 19), (9, 10), (9, 13), (9, 19), (10, 11), (10, 13), (11, 13), (11, 20), (12, 13), (12, 16), (12, 18), (13, 14), (13, 16), (13, 18), (13, 19), (13, 20), (14, 15), (14, 16), (14, 17), (14, 19), (15, 16), (15, 17), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [10, 11, 33], [[10, 11, 33]]⟩,
  ⟨[], 1, [32, 36], [[32, 33, 36]]⟩,
  ⟨[(2, 3)], 1, [34, 37], [[32, 34, 37]]⟩,
  ⟨[(0, 4)], 2, [6, 8], [[7, 8, 34], [6, 7, 10]]⟩,
  ⟨[(0, 4)], 1, [39, 47], [[37, 39, 47]]⟩,
  ⟨[(0, 4)], 2, [3, 5], [[4, 5, 47], [3, 4, 8]]⟩,
  ⟨[(0, 5)], 1, [30, 31], [[30, 31, 39]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(0, 5)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 5)], 1, [35, 41], [[35, 36, 41]]⟩,
  ⟨[], 1, [40, 44], [[40, 41, 44]]⟩,
  ⟨[(5, 7)], 1, [38, 43], [[35, 38, 43]]⟩,
  ⟨[(6, 7)], 2, [45, 46], [[40, 42, 45], [42, 43, 46]]⟩,
  ⟨[(6, 8)], 1, [26, 27], [[26, 27, 38]]⟩,
  ⟨[(0, 9)], 2, [25, 28], [[28, 29, 30], [25, 26, 29]]⟩,
  ⟨[(0, 8), (6, 9)], 2, [22, 23], [[23, 24, 46], [22, 24, 27]]⟩,
  ⟨[(7, 8)], 2, [19, 20], [[19, 21, 23], [20, 21, 45]]⟩,
  ⟨[(5, 9)], 1, [15, 16], [[15, 16, 44]]⟩,
  ⟨[(5, 10)], 2, [14, 17], [[17, 18, 20], [14, 15, 18]]⟩,
  ⟨[(1, 9), (5, 10)], 2, [9, 12], [[9, 11, 13], [12, 13, 16]]⟩,
  ⟨[(0, 2), (1, 4), (2, 3), (3, 9), (4, 10), (5, 10), (6, 10), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 71979593, 34431717961, 37449, 2121, 2249289, 17, 17453641, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [17], [], [], [21], [], [24], [], [], [0], [], [], [0, 1], [], [3], [], [2, 3], [], [], [5], [], [], [], [8], [], [10], [9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 24, 26, 27], [24, 27], [21, 23], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 21, 23, 24, 25, 26, 27], [8, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 5, 6, 7, 8, 11, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15], [5, 7, 8, 11, 13, 14], [8, 11, 14], [0, 1, 4], [2, 3, 6], [5, 7], [17, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2696


open D2696
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2696
namespace Bench.D2825
namespace D2825
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 15), (1, 18), (2, 3), (2, 15), (3, 4), (3, 12), (3, 13), (3, 14), (3, 15), (4, 5), (4, 12), (5, 6), (5, 12), (5, 19), (6, 7), (6, 19), (7, 8), (7, 16), (7, 19), (8, 9), (8, 13), (8, 16), (8, 17), (9, 10), (9, 17), (10, 11), (10, 17), (10, 20), (11, 18), (11, 20), (12, 13), (12, 16), (12, 19), (13, 14), (13, 16), (13, 17), (14, 15), (14, 17), (14, 18), (14, 20), (15, 18), (16, 19), (17, 20), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [11, 12, 40], [[11, 12, 40]]⟩,
  ⟨[(1, 2)], 1, [6, 7], [[6, 7, 12]]⟩,
  ⟨[], 1, [3, 4], [[3, 4, 7]]⟩,
  ⟨[(1, 3)], 2, [5, 42], [[4, 5, 44], [40, 42, 44]]⟩,
  ⟨[], 1, [43, 47], [[42, 43, 47]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 47]]⟩,
  ⟨[(5, 6)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(3, 5)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(4, 5)], 1, [41, 46], [[41, 43, 46]]⟩,
  ⟨[(3, 5)], 2, [29, 30], [[30, 31, 46], [29, 31, 33]]⟩,
  ⟨[(0, 5), (3, 6)], 2, [10, 39], [[37, 39, 41], [10, 11, 37]]⟩,
  ⟨[], 1, [24, 26], [[24, 26, 39]]⟩,
  ⟨[(6, 7)], 1, [25, 38], [[24, 25, 38]]⟩,
  ⟨[(5, 7)], 2, [9, 35], [[34, 35, 38], [9, 10, 34]]⟩,
  ⟨[(3, 7), (6, 8)], 2, [23, 27], [[27, 28, 30], [23, 26, 28]]⟩,
  ⟨[(6, 8)], 1, [36, 45], [[35, 36, 45]]⟩,
  ⟨[(5, 8)], 2, [20, 22], [[21, 22, 45], [20, 21, 25]]⟩,
  ⟨[(3, 9)], 1, [8, 14], [[8, 9, 14]]⟩,
  ⟨[(5, 9)], 2, [13, 17], [[13, 14, 16], [16, 17, 36]]⟩,
  ⟨[(3, 9)], 2, [15, 18], [[18, 19, 22], [15, 17, 19]]⟩,
  ⟨[(0, 4), (3, 5), (4, 5), (5, 9), (6, 10), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 1097, 2121, 17, 2400585, 68460873, 4, 139593, 2291441993],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [19], [], [25], [], [], [], [], [25, 26], [], [4], [], [2, 4], [], [], [1], [], [], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12], [6], [], [], [9], [], [8, 9], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27], [17], [11], [0, 1, 2, 3, 4, 5, 7], [2, 3, 4], [15], [0, 1, 2, 3, 4, 5, 7, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13], [25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15], [19, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18], [19, 23], [0, 1, 5], [8, 9, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2825


open D2825
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2825
namespace Bench.D2849
namespace D2849
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 14), (0, 19), (1, 2), (1, 14), (2, 3), (2, 12), (2, 14), (2, 20), (3, 4), (3, 20), (4, 5), (4, 18), (4, 20), (5, 6), (5, 15), (5, 18), (6, 7), (6, 13), (6, 15), (7, 8), (7, 13), (8, 9), (8, 13), (8, 17), (9, 10), (9, 12), (9, 16), (9, 17), (10, 11), (10, 16), (10, 19), (11, 19), (12, 14), (12, 16), (12, 17), (12, 20), (13, 15), (13, 17), (14, 16), (14, 19), (15, 17), (15, 18), (16, 19), (17, 18), (17, 20), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 33], [[1, 3, 33]]⟩,
  ⟨[(0, 1)], 1, [2, 41], [[2, 3, 41]]⟩,
  ⟨[(0, 2)], 1, [30, 32], [[30, 32, 33]]⟩,
  ⟨[(0, 2)], 2, [31, 40], [[31, 32, 44], [40, 41, 44]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 40]]⟩,
  ⟨[(2, 3)], 2, [26, 27], [[26, 28, 31], [27, 28, 35]]⟩,
  ⟨[(2, 4)], 1, [7, 8], [[7, 8, 34]]⟩,
  ⟨[(4, 5)], 1, [9, 37], [[7, 9, 37]]⟩,
  ⟨[(2, 5)], 2, [29, 46], [[27, 29, 36], [36, 37, 46]]⟩,
  ⟨[(1, 5), (4, 6)], 2, [0, 4], [[0, 2, 5], [4, 5, 8]]⟩,
  ⟨[(1, 6)], 1, [23, 25], [[23, 25, 29]]⟩,
  ⟨[], 1, [24, 39], [[24, 25, 39]]⟩,
  ⟨[(4, 8)], 1, [45, 47], [[45, 46, 47]]⟩,
  ⟨[(4, 9)], 2, [38, 43], [[38, 39, 42], [42, 43, 45]]⟩,
  ⟨[(8, 9)], 1, [19, 20], [[19, 20, 38]]⟩,
  ⟨[(8, 9)], 2, [15, 17], [[15, 16, 20], [16, 17, 43]]⟩,
  ⟨[(7, 9), (8, 10)], 2, [18, 21], [[18, 19, 22], [21, 22, 24]]⟩,
  ⟨[(4, 9), (8, 10)], 2, [12, 14], [[12, 13, 17], [13, 14, 47]]⟩,
  ⟨[(2, 9)], 2, [6, 10], [[10, 11, 14], [6, 9, 11]]⟩,
  ⟨[(0, 5), (2, 9), (3, 10), (4, 9), (5, 7), (6, 9), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 562257, 4, 70737, 279221329, 35951697, 9297, 8, 529],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [14], [], [], [14, 15], [], [], [1], [], [], [0, 1], [], [], [2], [], [], [6], [], [4], [], [4, 5], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18], [], [13], [], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [14, 15, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18], [18], [6, 8], [4, 5, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22], [26], [4, 5, 6, 8, 9, 12], [2, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 26], [2, 4, 5, 6, 7, 8, 9, 10, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 3]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2849


open D2849
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2849
namespace Bench.D2850
namespace D2850
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 14), (0, 17), (1, 2), (1, 14), (2, 3), (2, 14), (2, 19), (3, 4), (3, 19), (4, 5), (4, 16), (4, 19), (5, 6), (5, 12), (5, 16), (5, 20), (6, 7), (6, 20), (7, 8), (7, 18), (7, 20), (8, 9), (8, 15), (8, 18), (9, 10), (9, 13), (9, 15), (10, 11), (10, 13), (11, 13), (11, 17), (12, 14), (12, 16), (12, 17), (12, 20), (13, 15), (13, 17), (14, 16), (14, 19), (15, 17), (15, 18), (16, 19), (17, 18), (17, 20), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [32, 33, 39], [[32, 33, 39]]⟩,
  ⟨[(0, 2)], 1, [30, 31], [[30, 31, 32]]⟩,
  ⟨[(0, 3)], 1, [38, 42], [[38, 39, 42]]⟩,
  ⟨[(0, 4)], 2, [27, 29], [[28, 29, 38], [27, 28, 31]]⟩,
  ⟨[(1, 4)], 1, [4], [[1, 4, 33]]⟩,
  ⟨[(0, 4)], 1, [43, 45], [[42, 43, 45]]⟩,
  ⟨[(0, 5)], 1, [2, 36], [[2, 4, 36]]⟩,
  ⟨[(0, 5)], 2, [37, 47], [[36, 37, 46], [45, 46, 47]]⟩,
  ⟨[(4, 6)], 1, [25, 26], [[25, 26, 43]]⟩,
  ⟨[(4, 6)], 2, [21, 23], [[21, 22, 26], [22, 23, 47]]⟩,
  ⟨[(1, 6), (4, 7)], 2, [24], [[24, 25, 29]]⟩,
  ⟨[(0, 6)], 1, [3, 34], [[2, 3, 34]]⟩,
  ⟨[], 1, [35, 40], [[34, 35, 40]]⟩,
  ⟨[(5, 8)], 2, [17, 18], [[16, 18, 37], [16, 17, 35]]⟩,
  ⟨[(7, 8)], 1, [12, 13], [[12, 13, 17]]⟩,
  ⟨[(5, 8)], 2, [14, 41], [[13, 14, 44], [40, 41, 44]]⟩,
  ⟨[(4, 8), (7, 9)], 2, [15, 19], [[19, 20, 23], [15, 18, 20]]⟩,
  ⟨[(4, 9)], 1, [10, 11], [[10, 11, 14]]⟩,
  ⟨[(7, 9)], 2, [7, 8], [[8, 9, 41], [7, 9, 11]]⟩,
  ⟨[(6, 9)], 2, [0, 5], [[5, 6, 8], [0, 3, 6]]⟩,
  ⟨[(0, 9), (1, 10), (2, 6), (3, 7), (4, 5), (5, 8), (6, 8), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 287872161, 8, 36213921, 9377, 16, 4756641, 545, 267425],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [1], [], [0, 1], [], [], [3], [], [], [3, 4], [], [0, 1, 2, 3, 4, 7, 8, 9, 11, 12, 13], [9], [], [], [6], [], [], [5, 6], [], [], [15], [], [], [14], [], [24], [24, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27], [13], [0, 1, 2, 3, 4, 7, 8, 12, 13], [20], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13], [14, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25], [0, 1, 2, 3, 4, 7, 8], [0, 1, 2], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21], [15, 17], [3, 4, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 20], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 18, 20], [5, 6, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2850


open D2850
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2850
namespace Bench.D2852
namespace D2852
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 13), (0, 14), (0, 20), (1, 2), (1, 14), (2, 3), (2, 14), (2, 17), (3, 4), (3, 17), (4, 5), (4, 15), (4, 16), (4, 17), (5, 6), (5, 16), (6, 7), (6, 12), (6, 16), (6, 18), (7, 8), (7, 18), (8, 9), (8, 18), (8, 19), (9, 10), (9, 19), (10, 11), (10, 19), (10, 20), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 18), (13, 18), (13, 19), (13, 20), (14, 15), (14, 17), (15, 16), (15, 17), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [5, 33], [[1, 5, 33]]⟩,
  ⟨[], 1, [30, 32], [[30, 32, 33]]⟩,
  ⟨[], 1, [31, 47], [[31, 32, 47]]⟩,
  ⟨[(0, 2)], 2, [3, 40], [[40, 41, 47], [3, 5, 41]]⟩,
  ⟨[(2, 3)], 1, [2, 34], [[2, 3, 34]]⟩,
  ⟨[(3, 4)], 1, [4, 35], [[2, 4, 35]]⟩,
  ⟨[], 1, [36, 42], [[35, 36, 42]]⟩,
  ⟨[(5, 6)], 1, [37, 44], [[36, 37, 44]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 44]]⟩,
  ⟨[(5, 8)], 2, [16, 43], [[14, 16, 45], [42, 43, 45]]⟩,
  ⟨[(2, 7), (3, 8)], 2, [38, 46], [[34, 38, 39], [39, 40, 46]]⟩,
  ⟨[(5, 8)], 1, [13, 18], [[13, 15, 18]]⟩,
  ⟨[(6, 8)], 2, [17, 20], [[17, 18, 21], [20, 21, 37]]⟩,
  ⟨[(7, 8)], 2, [22], [[20, 22, 38]]⟩,
  ⟨[(2, 8)], 1, [11, 12], [[11, 12, 16]]⟩,
  ⟨[(3, 8)], 2, [8, 9], [[8, 10, 12], [9, 10, 43]]⟩,
  ⟨[(4, 8)], 2, [0, 6], [[6, 7, 9], [0, 4, 7]]⟩,
  ⟨[(0, 9)], 1, [28, 29], [[28, 29, 31]]⟩,
  ⟨[(5, 9)], 2, [25, 26], [[25, 27, 29], [26, 27, 46]]⟩,
  ⟨[(2, 9)], 2, [19, 23], [[23, 24, 26], [19, 22, 24]]⟩,
  ⟨[(0, 8), (1, 8), (2, 4), (4, 6), (5, 7), (6, 9), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 16, 18753, 35137, 1089, 4335937, 143272257, 32],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [], [6], [], [5, 6], [], [], [7], [], [], [], [7, 9], [], [13], [], [5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 18, 19, 20, 21], [11, 13], [], [], [1], [], [0, 1], [], [], [2], [], [2, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [22], [21], [5, 6, 7, 8, 9, 16, 17, 20, 21], [5, 6, 7, 8, 9, 16, 17, 18, 19, 20, 21], [5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22], [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [24], [5, 6, 7, 8, 9, 16, 17], [5, 6, 8], [18], [7, 9, 16], [0, 1, 3], [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2852


open D2852
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2852
noncomputable def D2644seed1_0 := weave 18 Bench.D2644.init Bench.D2694.init
noncomputable def D2644seed1_1 := weave 18 Bench.D2695.init Bench.D2696.init
noncomputable def D2644seed1_2 := weave 18 Bench.D2825.init Bench.D2849.init
noncomputable def D2644seed1_3 := weave 18 Bench.D2850.init Bench.D2852.init
noncomputable def D2644seed2_0 := weave 19 D2644seed1_0 D2644seed1_1
noncomputable def D2644seed2_1 := weave 19 D2644seed1_2 D2644seed1_3
noncomputable def D2644seed3_0 := weave 20 D2644seed2_0 D2644seed2_1
theorem D2644v0 : Verified Wide12x3.dims Wide12x3.wires D2644seed3_0 0 D2644seed3_0 := start _ _ _
theorem D2644ck10 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 10 D2644seed3_0 = true := by decide +kernel
theorem D2644v10 : Verified Wide12x3.dims Wide12x3.wires D2644seed3_0 10 (validMask Wide12x3.dims) := chunk_verified (n:=10) Wide12x3.good Wide12x3.perm D2644v0 D2644ck10
theorem D2644split3_0 : Full Wide12x2.dims Wide12x2.wires D2644seed2_0 10 ∧ Full Wide12x2.dims Wide12x2.wires D2644seed2_1 10 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D2644v10
theorem D2644split2_0 : Full Wide12x1.dims Wide12x1.wires D2644seed1_0 10 ∧ Full Wide12x1.dims Wide12x1.wires D2644seed1_1 10 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2644split3_0.1
theorem D2644split2_1 : Full Wide12x1.dims Wide12x1.wires D2644seed1_2 10 ∧ Full Wide12x1.dims Wide12x1.wires D2644seed1_3 10 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2644split3_0.2
theorem D2644split1_0 : Full gs net Bench.D2644.init 10 ∧ Full gs net Bench.D2694.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2644split2_0.1
theorem D2644split1_1 : Full gs net Bench.D2695.init 10 ∧ Full gs net Bench.D2696.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2644split2_0.2
theorem D2644split1_2 : Full gs net Bench.D2825.init 10 ∧ Full gs net Bench.D2849.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2644split2_1.1
theorem D2644split1_3 : Full gs net Bench.D2850.init 10 ∧ Full gs net Bench.D2852.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2644split2_1.2
theorem Bench.D2644.result : Certified Bench.D2644.D2644.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2644.program_ok routing D2644split1_0.1
#print axioms Bench.D2644.result
theorem Bench.D2694.result : Certified Bench.D2694.D2694.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2694.program_ok routing D2644split1_0.2
#print axioms Bench.D2694.result
theorem Bench.D2695.result : Certified Bench.D2695.D2695.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2695.program_ok routing D2644split1_1.1
#print axioms Bench.D2695.result
theorem Bench.D2696.result : Certified Bench.D2696.D2696.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2696.program_ok routing D2644split1_1.2
#print axioms Bench.D2696.result
theorem Bench.D2825.result : Certified Bench.D2825.D2825.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2825.program_ok routing D2644split1_2.1
#print axioms Bench.D2825.result
theorem Bench.D2849.result : Certified Bench.D2849.D2849.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2849.program_ok routing D2644split1_2.2
#print axioms Bench.D2849.result
theorem Bench.D2850.result : Certified Bench.D2850.D2850.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2850.program_ok routing D2644split1_3.1
#print axioms Bench.D2850.result
theorem Bench.D2852.result : Certified Bench.D2852.D2852.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2852.program_ok routing D2644split1_3.2
#print axioms Bench.D2852.result
