import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D2642
namespace D2642
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 14), (1, 15), (1, 20), (2, 3), (2, 15), (2, 16), (3, 4), (3, 12), (3, 16), (4, 5), (4, 12), (5, 6), (5, 12), (5, 19), (6, 7), (6, 19), (7, 8), (7, 13), (7, 19), (8, 9), (8, 13), (8, 17), (9, 10), (9, 17), (10, 11), (10, 17), (10, 18), (11, 18), (11, 20), (12, 13), (12, 16), (12, 19), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (13, 19), (14, 15), (14, 18), (14, 20), (15, 16), (17, 18), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[(0, 1)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[(0, 2)], 1, [31, 47], [[31, 32, 47]]⟩,
  ⟨[(0, 2)], 2, [4, 43], [[4, 6, 44], [43, 44, 47]]⟩,
  ⟨[(2, 3)], 1, [5, 42], [[4, 5, 42]]⟩,
  ⟨[(2, 3)], 2, [37, 40], [[36, 40, 43], [36, 37, 42]]⟩,
  ⟨[(3, 4)], 1, [38, 45], [[37, 38, 45]]⟩,
  ⟨[(2, 4)], 2, [3, 9], [[3, 5, 8], [8, 9, 45]]⟩,
  ⟨[(0, 5)], 1, [28, 30], [[28, 30, 31]]⟩,
  ⟨[(3, 5)], 2, [29, 39], [[29, 30, 46], [39, 40, 46]]⟩,
  ⟨[(2, 6)], 1, [33, 34], [[33, 34, 38]]⟩,
  ⟨[(0, 6)], 2, [7, 11], [[11, 12, 34], [7, 9, 12]]⟩,
  ⟨[], 1, [10, 14], [[10, 11, 14]]⟩,
  ⟨[], 1, [13, 16], [[13, 14, 16]]⟩,
  ⟨[(0, 8)], 2, [17, 41], [[16, 17, 35], [33, 35, 41]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 41]]⟩,
  ⟨[(8, 9)], 2, [15, 18], [[15, 17, 19], [18, 19, 22]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [20, 25], [[24, 25, 39], [20, 21, 24]]⟩,
  ⟨[(5, 9)], 2, [23, 26], [[26, 27, 29], [23, 25, 27]]⟩,
  ⟨[(0, 1), (1, 4), (2, 6), (3, 7), (5, 6), (6, 8), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2185, 2401417, 17, 33, 521, 34907273, 1150592137, 140425, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [26], [], [17], [], [], [], [12], [], [10], [], [9, 10], [], [], [4], [], [], [4, 5], [], [3], [], [], [1], [], [0, 1], [], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [4, 5, 6, 7, 8, 9, 10], [11, 12], [7, 9, 10], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 21, 22], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [2, 3], [0, 1, 2, 3, 14, 15], [4, 5, 6], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22], [23, 26], [17, 18], [0, 1, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2642


open D2642
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2642
namespace Bench.D2646
namespace D2646
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 18), (2, 19), (3, 4), (3, 18), (4, 5), (4, 14), (4, 18), (5, 6), (5, 14), (6, 7), (6, 14), (6, 15), (7, 8), (7, 15), (7, 16), (8, 9), (8, 16), (8, 17), (9, 10), (9, 12), (9, 13), (9, 17), (10, 11), (10, 13), (11, 13), (11, 20), (12, 13), (12, 17), (12, 18), (12, 19), (13, 19), (13, 20), (14, 15), (14, 18), (15, 16), (15, 18), (16, 17), (16, 18), (17, 18), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[], 1, [31, 38], [[31, 32, 38]]⟩,
  ⟨[], 1, [37, 47], [[37, 38, 47]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 47], [0, 2, 5]]⟩,
  ⟨[], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[], 1, [7, 46], [[7, 8, 46]]⟩,
  ⟨[(0, 4)], 2, [33, 35], [[35, 36, 46], [33, 36, 37]]⟩,
  ⟨[], 1, [34, 45], [[34, 35, 45]]⟩,
  ⟨[(4, 6)], 2, [27, 28], [[26, 28, 34], [26, 27, 33]]⟩,
  ⟨[(4, 6)], 1, [43, 44], [[43, 44, 45]]⟩,
  ⟨[(4, 7)], 2, [22, 23], [[23, 24, 43], [22, 24, 28]]⟩,
  ⟨[(4, 7)], 1, [41, 42], [[41, 42, 44]]⟩,
  ⟨[(4, 8)], 2, [19, 20], [[19, 21, 23], [20, 21, 41]]⟩,
  ⟨[(1, 7), (5, 8)], 2, [25, 29], [[25, 27, 30], [29, 30, 31]]⟩,
  ⟨[(5, 8)], 1, [16, 18], [[16, 18, 20]]⟩,
  ⟨[(4, 8)], 2, [17, 40], [[39, 40, 42], [17, 18, 39]]⟩,
  ⟨[(0, 9)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(0, 9)], 2, [9, 12], [[12, 13, 40], [9, 10, 13]]⟩,
  ⟨[(8, 9)], 2, [11, 14], [[11, 12, 15], [14, 15, 17]]⟩,
  ⟨[(0, 2), (1, 3), (3, 8), (4, 9), (5, 10), (6, 9), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[71912009, 139020873, 4681, 281161, 2181705, 17386057, 137, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [24], [], [], [22], [], [4], [], [], [3, 4], [], [0], [], [0, 1], [], [], [7], [], [], [10], [], [], [], [], [14], [], [8], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [17], [14, 16], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 18], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 6], [2, 3, 4], [7, 11], [0, 1, 2, 3, 4, 5, 6], [10, 13], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 15], [21, 22], [23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2646


open D2646
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2646
namespace Bench.D2647
namespace D2647
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 14), (1, 21), (2, 3), (2, 12), (2, 14), (3, 4), (3, 12), (3, 20), (4, 5), (4, 18), (4, 20), (5, 6), (5, 17), (5, 18), (6, 7), (6, 17), (6, 19), (7, 8), (7, 19), (8, 9), (8, 16), (8, 19), (9, 10), (9, 13), (9, 16), (10, 11), (10, 13), (10, 15), (11, 15), (11, 21), (12, 13), (12, 14), (12, 20), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (13, 20), (14, 15), (14, 21), (15, 21), (16, 17), (16, 19), (17, 18), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [43, 44, 45], [[43, 44, 45]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 45]]⟩,
  ⟨[(0, 3)], 1, [37, 38], [[37, 38, 43]]⟩,
  ⟨[(2, 3)], 2, [29, 30], [[30, 31, 38], [29, 31, 32]]⟩,
  ⟨[(2, 4)], 1, [34, 35], [[34, 35, 37]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 35]]⟩,
  ⟨[(5, 6)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(4, 6)], 2, [11, 42], [[10, 11, 36], [34, 36, 42]]⟩,
  ⟨[(1, 6), (5, 7)], 2, [3, 5], [[3, 4, 8], [4, 5, 44]]⟩,
  ⟨[(5, 7)], 1, [41, 50], [[41, 42, 50]]⟩,
  ⟨[(1, 7)], 2, [9, 13], [[13, 14, 50], [9, 11, 14]]⟩,
  ⟨[(1, 8)], 1, [40, 48], [[40, 41, 48]]⟩,
  ⟨[(1, 8)], 2, [12, 16], [[16, 17, 48], [12, 13, 17]]⟩,
  ⟨[(0, 9)], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(5, 8)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(0, 8)], 1, [15, 19], [[15, 16, 19]]⟩,
  ⟨[], 1, [20, 49], [[19, 20, 49]]⟩,
  ⟨[(1, 9)], 2, [39, 47], [[39, 40, 46], [46, 47, 49]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 47]]⟩,
  ⟨[(1, 10)], 2, [18, 21], [[21, 22, 25], [18, 20, 22]]⟩,
  ⟨[(2, 10), (9, 11)], 2, [26, 28], [[27, 28, 39], [26, 27, 30]]⟩,
  ⟨[(1, 10)], 2, [23], [[23, 24, 28]]⟩,
  ⟨[(1, 6), (2, 4), (3, 7), (4, 5), (5, 8), (6, 8), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 145003081, 17, 2225377865, 19173961, 70217, 8777, 1086025, 2121, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [10], [], [], [18], [], [22], [], [], [], [16], [], [], [13], [], [9], [], [], [4], [], [], [3, 4], [], [], [0], [], [2], [], [26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 20, 21, 22], [18, 23], [20, 22], [0, 1, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], [2, 25], [0, 1], [0, 1, 3, 4, 5, 6, 7, 8, 9], [0, 1, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14], [0, 1, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27], [10, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29], [3, 4, 5, 7, 8, 9], [3, 4, 5], [12, 13], [8, 9], [15, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2647


open D2647
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2647
namespace Bench.D2648
namespace D2648
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (1, 2), (1, 12), (1, 17), (1, 18), (2, 3), (2, 17), (3, 4), (3, 17), (3, 19), (4, 5), (4, 19), (4, 21), (5, 6), (5, 16), (5, 21), (6, 7), (6, 16), (7, 8), (7, 15), (7, 16), (7, 18), (8, 9), (8, 15), (9, 10), (9, 14), (9, 15), (10, 11), (10, 13), (10, 14), (11, 12), (11, 13), (12, 13), (12, 18), (13, 14), (13, 18), (14, 15), (14, 18), (15, 18), (16, 18), (16, 20), (16, 21), (17, 18), (17, 19), (17, 20), (18, 20), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [29, 30, 33], [[29, 30, 33]]⟩,
  ⟨[], 1, [32, 34], [[32, 33, 34]]⟩,
  ⟨[], 1, [35, 37], [[34, 35, 37]]⟩,
  ⟨[(1, 3)], 2, [31, 39], [[36, 37, 39], [30, 31, 36]]⟩,
  ⟨[(3, 4)], 1, [26, 27], [[26, 27, 31]]⟩,
  ⟨[(3, 4)], 2, [28, 40], [[27, 28, 38], [38, 39, 40]]⟩,
  ⟨[(2, 5)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(1, 4)], 2, [0, 6], [[4, 6, 35], [0, 2, 4]]⟩,
  ⟨[(1, 5)], 1, [24, 25], [[24, 25, 28]]⟩,
  ⟨[(2, 5)], 2, [20, 23], [[20, 21, 25], [21, 23, 40]]⟩,
  ⟨[], 1, [22, 41], [[22, 23, 41]]⟩,
  ⟨[(6, 7)], 1, [18, 19], [[18, 19, 22]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 19]]⟩,
  ⟨[], 1, [17, 43], [[16, 17, 43]]⟩,
  ⟨[(6, 9)], 2, [47, 50], [[41, 42, 47], [42, 43, 50]]⟩,
  ⟨[], 1, [48, 49], [[48, 49, 50]]⟩,
  ⟨[(6, 10)], 2, [12, 13], [[13, 14, 49], [12, 14, 17]]⟩,
  ⟨[(1, 10), (9, 11)], 2, [5, 46], [[5, 6, 44], [44, 46, 47]]⟩,
  ⟨[(6, 10)], 2, [45], [[45, 46, 48]]⟩,
  ⟨[], 2, [9, 10], [[9, 11, 13], [10, 11, 45]]⟩,
  ⟨[(6, 9)], 2, [3, 7], [[7, 8, 10], [3, 5, 8]]⟩,
  ⟨[(0, 4), (1, 9), (2, 10), (3, 6), (4, 9), (5, 8), (6, 7), (7, 8), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 1158976137, 152343177, 2396809, 70281, 33, 65, 2185, 4398046581385, 17033],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [20], [], [], [], [1], [], [0, 1], [], [], [2], [], [], [], [8], [], [13], [], [], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [], [16], [], [], [16, 18], [], [], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29], [29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27], [19, 20], [24, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 25, 26], [16, 18, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [], [8, 12], [5], [0, 1, 3], [0, 1, 2, 3, 4, 7, 8, 9, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12], [2, 7, 8, 9, 11, 12], [2, 7], [8, 11, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2648


open D2648
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2648
namespace Bench.D2667
namespace D2667
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 13), (1, 19), (2, 3), (2, 13), (2, 14), (2, 16), (3, 4), (3, 12), (3, 16), (4, 5), (4, 12), (4, 21), (5, 6), (5, 21), (6, 7), (6, 20), (6, 21), (7, 8), (7, 18), (7, 20), (8, 9), (8, 18), (9, 10), (9, 17), (9, 18), (10, 11), (10, 17), (11, 17), (11, 19), (12, 16), (12, 18), (12, 20), (12, 21), (13, 14), (13, 15), (13, 19), (14, 15), (14, 16), (14, 18), (15, 17), (15, 18), (15, 19), (16, 18), (17, 18), (17, 19), (18, 20), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 39, 45], [[38, 39, 45]]⟩,
  ⟨[(0, 2)], 1, [37, 40], [[37, 38, 40]]⟩,
  ⟨[(1, 3)], 1, [4, 5], [[4, 5, 39]]⟩,
  ⟨[(2, 4)], 2, [3, 8], [[7, 8, 37], [3, 4, 7]]⟩,
  ⟨[(1, 4)], 1, [42, 44], [[40, 42, 44]]⟩,
  ⟨[(1, 5)], 2, [9, 46], [[41, 42, 46], [8, 9, 41]]⟩,
  ⟨[(0, 4), (1, 5)], 2, [47, 48], [[43, 45, 48], [43, 44, 47]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 48]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(2, 5)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(4, 5)], 1, [27, 28], [[27, 28, 47]]⟩,
  ⟨[(2, 6)], 2, [26, 29], [[26, 27, 30], [29, 30, 31]]⟩,
  ⟨[(1, 6)], 1, [33, 34], [[33, 34, 46]]⟩,
  ⟨[(0, 7)], 2, [6, 11], [[6, 9, 12], [11, 12, 33]]⟩,
  ⟨[(0, 7)], 1, [35, 49], [[34, 35, 49]]⟩,
  ⟨[(7, 8)], 1, [36, 50], [[35, 36, 50]]⟩,
  ⟨[], 1, [19, 20], [[19, 20, 50]]⟩,
  ⟨[(7, 10)], 2, [18, 22], [[18, 19, 23], [22, 23, 49]]⟩,
  ⟨[(2, 9)], 2, [21, 24], [[24, 25, 28], [21, 22, 25]]⟩,
  ⟨[(0, 9), (8, 10)], 2, [10, 15], [[14, 15, 36], [10, 11, 14]]⟩,
  ⟨[(7, 9)], 2, [13, 16], [[16, 17, 20], [13, 15, 17]]⟩,
  ⟨[(0, 4), (1, 3), (2, 6), (3, 7), (4, 9), (5, 10), (7, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2121, 17, 265, 274877906961, 521, 153429065, 4531273, 4, 599113, 33865],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [17], [], [26], [], [], [], [], [11], [], [3], [], [], [1], [], [], [0, 1], [], [], [6], [], [5], [], [], [4, 5], [], [14], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [11, 12], [0, 1, 2, 3, 6, 7, 8, 9, 10], [0, 1, 2, 3, 8, 9], [2, 3], [25, 26], [], [17, 27], [25, 26, 28], [23], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 21, 22, 23, 24, 25, 26, 28], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 22, 23, 24, 25, 26, 28], [17, 27, 29], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13], [4, 5, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [6, 7], [0, 1, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2667


open D2667
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2667
namespace Bench.D2711
namespace D2711
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 13), (1, 21), (2, 3), (2, 13), (2, 19), (2, 20), (3, 4), (3, 16), (3, 20), (4, 5), (4, 12), (4, 16), (5, 6), (5, 12), (6, 7), (6, 12), (6, 18), (7, 8), (7, 17), (7, 18), (8, 9), (8, 17), (9, 10), (9, 15), (9, 17), (10, 11), (10, 15), (11, 15), (11, 21), (12, 16), (12, 18), (13, 15), (13, 19), (13, 21), (14, 15), (14, 16), (14, 18), (14, 19), (14, 20), (15, 17), (15, 18), (15, 19), (15, 21), (16, 18), (16, 20), (17, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [39, 40, 47], [[39, 40, 47]]⟩,
  ⟨[(0, 2)], 1, [42, 48], [[39, 42, 48]]⟩,
  ⟨[(1, 3)], 1, [38, 44], [[38, 40, 44]]⟩,
  ⟨[(2, 4)], 2, [45, 50], [[41, 42, 50], [38, 41, 45]]⟩,
  ⟨[], 1, [8, 9], [[8, 9, 50]]⟩,
  ⟨[(3, 5)], 2, [7, 35], [[35, 36, 45], [7, 8, 36]]⟩,
  ⟨[(4, 5)], 1, [3, 4], [[3, 4, 7]]⟩,
  ⟨[(4, 5)], 2, [5, 46], [[4, 5, 37], [35, 37, 46]]⟩,
  ⟨[(1, 5), (3, 6)], 2, [6, 11], [[11, 12, 48], [6, 9, 12]]⟩,
  ⟨[(1, 6)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(3, 6)], 2, [31], [[31, 32, 46]]⟩,
  ⟨[(1, 6)], 1, [10, 15], [[10, 11, 15]]⟩,
  ⟨[(0, 6)], 2, [14, 34], [[33, 34, 47], [14, 15, 33]]⟩,
  ⟨[(2, 7)], 1, [43, 49], [[43, 44, 49]]⟩,
  ⟨[(1, 8)], 1, [29, 30], [[29, 30, 31]]⟩,
  ⟨[(7, 8)], 2, [26, 28], [[26, 27, 30], [27, 28, 43]]⟩,
  ⟨[(2, 9)], 1, [19, 20], [[19, 20, 34]]⟩,
  ⟨[(6, 10)], 2, [13, 16], [[16, 17, 19], [13, 14, 17]]⟩,
  ⟨[(1, 9), (6, 10)], 2, [18, 22], [[18, 20, 23], [22, 23, 49]]⟩,
  ⟨[(2, 9)], 2, [21, 24], [[21, 22, 25], [24, 25, 28]]⟩,
  ⟨[(0, 3), (1, 4), (2, 5), (5, 6), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17481, 17, 275031336009, 153429065, 2121, 4531273, 1123401, 265, 521, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [16], [], [21], [], [], [], [], [18], [], [], [13], [], [5], [], [4, 5], [], [], [], [2], [], [0], [], [], [0, 1], [], [7], [7, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [12, 13], [4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29], [21, 23], [16, 19], [], [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 27, 29], [0, 1, 2, 3, 8, 10, 27], [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 17, 18, 24, 25, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 17, 18, 27, 28, 29], [0, 1, 8], [0, 1, 2, 3, 8, 10], [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 17, 18, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [4, 5, 6, 11, 12, 13], [17, 18], [2, 3], [24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2711


open D2711
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2711
namespace Bench.D2826
namespace D2826
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 14), (1, 18), (2, 3), (2, 12), (2, 13), (2, 14), (3, 4), (3, 12), (3, 15), (4, 5), (4, 15), (5, 6), (5, 15), (5, 19), (6, 7), (6, 16), (6, 19), (7, 8), (7, 16), (8, 9), (8, 13), (8, 16), (8, 17), (9, 10), (9, 17), (10, 11), (10, 17), (10, 20), (11, 18), (11, 20), (12, 13), (12, 15), (12, 16), (12, 19), (13, 14), (13, 16), (13, 17), (14, 17), (14, 18), (14, 20), (15, 19), (16, 19), (17, 20), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[], 1, [33, 47], [[32, 33, 47]]⟩,
  ⟨[], 1, [42, 43], [[42, 43, 47]]⟩,
  ⟨[(0, 3)], 2, [0, 4], [[4, 5, 42], [0, 2, 5]]⟩,
  ⟨[(0, 3)], 1, [41, 46], [[41, 43, 46]]⟩,
  ⟨[(3, 4)], 1, [38, 40], [[38, 40, 41]]⟩,
  ⟨[(0, 5)], 2, [3, 8], [[8, 9, 38], [3, 4, 9]]⟩,
  ⟨[(0, 5)], 1, [24, 26], [[24, 26, 40]]⟩,
  ⟨[(5, 6)], 1, [25, 39], [[24, 25, 39]]⟩,
  ⟨[(0, 6)], 2, [7, 36], [[34, 36, 39], [7, 8, 34]]⟩,
  ⟨[(1, 6), (3, 7)], 2, [29, 30], [[30, 31, 46], [29, 31, 33]]⟩,
  ⟨[(1, 7)], 1, [6, 11], [[6, 7, 11]]⟩,
  ⟨[], 1, [12, 35], [[11, 12, 35]]⟩,
  ⟨[(3, 8)], 2, [44, 45], [[35, 37, 44], [36, 37, 45]]⟩,
  ⟨[(1, 8), (5, 9)], 2, [23, 27], [[23, 26, 28], [27, 28, 30]]⟩,
  ⟨[(3, 9)], 1, [10, 14], [[10, 12, 14]]⟩,
  ⟨[(1, 9)], 2, [13, 17], [[13, 14, 16], [16, 17, 44]]⟩,
  ⟨[(5, 9)], 2, [15, 19], [[15, 17, 20], [19, 20, 45]]⟩,
  ⟨[(0, 9)], 2, [18, 21], [[18, 19, 22], [21, 22, 25]]⟩,
  ⟨[(0, 2), (1, 4), (2, 7), (3, 4), (4, 5), (5, 7), (6, 9), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 265, 17, 4169, 566345, 69510217, 4, 140361, 2292491337],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [24], [], [], [], [20], [], [12], [], [], [6], [], [4, 6], [], [], [], [2], [], [0], [], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 15, 16, 17], [0, 1], [], [], [7], [], [7, 8], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [14], [16], [11, 12], [2, 3, 4, 5, 6, 9, 10, 11, 12], [4, 5, 6, 9, 11, 12], [19, 20], [2, 3, 4, 5, 6, 9, 10, 11, 12, 15, 16], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21], [23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22], [4, 5, 6], [2, 3], [7, 8, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2826


open D2826
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2826
namespace Bench.D2848
namespace D2848
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 13), (0, 18), (1, 2), (1, 18), (2, 3), (2, 18), (2, 20), (3, 4), (3, 19), (3, 20), (4, 5), (4, 19), (5, 6), (5, 17), (5, 19), (6, 7), (6, 12), (6, 15), (6, 17), (7, 8), (7, 15), (8, 9), (8, 15), (8, 16), (9, 10), (9, 14), (9, 16), (10, 11), (10, 14), (11, 13), (11, 14), (12, 13), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 16), (14, 16), (15, 16), (17, 18), (17, 19), (17, 20), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 32], [[1, 3, 32]]⟩,
  ⟨[(0, 1)], 1, [2, 34], [[2, 3, 34]]⟩,
  ⟨[], 1, [36, 40], [[34, 36, 40]]⟩,
  ⟨[(0, 2)], 2, [33, 41], [[39, 40, 41], [32, 33, 39]]⟩,
  ⟨[(1, 3)], 1, [4, 38], [[2, 4, 38]]⟩,
  ⟨[(0, 4)], 1, [35, 42], [[35, 36, 42]]⟩,
  ⟨[(4, 5)], 1, [19, 20], [[19, 20, 35]]⟩,
  ⟨[(0, 6)], 2, [21, 43], [[19, 21, 37], [37, 38, 43]]⟩,
  ⟨[(4, 6)], 1, [25, 26], [[25, 26, 42]]⟩,
  ⟨[(0, 7)], 2, [18, 22], [[22, 23, 25], [18, 20, 23]]⟩,
  ⟨[(0, 6), (1, 7)], 2, [24, 28], [[28, 29, 41], [24, 26, 29]]⟩,
  ⟨[(5, 7)], 1, [15, 16], [[15, 16, 21]]⟩,
  ⟨[], 1, [17, 44], [[16, 17, 44]]⟩,
  ⟨[(4, 8)], 2, [46, 47], [[43, 45, 46], [44, 45, 47]]⟩,
  ⟨[(8, 9)], 1, [8, 9], [[8, 9, 46]]⟩,
  ⟨[(8, 9)], 2, [7, 11], [[7, 9, 12], [11, 12, 47]]⟩,
  ⟨[(4, 9)], 2, [10, 13], [[10, 11, 14], [13, 14, 17]]⟩,
  ⟨[(2, 9), (5, 10)], 2, [27, 30], [[27, 28, 31], [30, 31, 33]]⟩,
  ⟨[(3, 9), (8, 10)], 2, [0, 5], [[0, 4, 6], [5, 6, 8]]⟩,
  ⟨[(0, 9), (1, 10), (2, 4), (3, 4), (4, 5), (5, 7), (6, 9), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 289711265, 1090721, 71607457, 74913, 16, 2209, 545],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [0], [], [0, 1], [], [], [], [6], [], [4], [], [], [4, 5], [], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 19, 22], [], [12], [], [16], [], [15, 16], [], [], [], [14], [], [2], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [2, 3], [26], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 19, 20, 22], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 19, 22], [22], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26], [13, 14], [15, 16, 17], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11], [4, 5, 11], [4, 5, 6, 7, 10, 11], [0, 1, 8], [6, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2848


open D2848
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2848
noncomputable def D2642seed1_0 := weave 18 Bench.D2642.init Bench.D2646.init
noncomputable def D2642seed1_1 := weave 18 Bench.D2647.init Bench.D2648.init
noncomputable def D2642seed1_2 := weave 18 Bench.D2667.init Bench.D2711.init
noncomputable def D2642seed1_3 := weave 18 Bench.D2826.init Bench.D2848.init
noncomputable def D2642seed2_0 := weave 19 D2642seed1_0 D2642seed1_1
noncomputable def D2642seed2_1 := weave 19 D2642seed1_2 D2642seed1_3
noncomputable def D2642seed3_0 := weave 20 D2642seed2_0 D2642seed2_1
theorem D2642v0 : Verified Wide12x3.dims Wide12x3.wires D2642seed3_0 0 D2642seed3_0 := start _ _ _
theorem D2642ck7 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 7 D2642seed3_0 = true := by decide +kernel
theorem D2642v7 : Verified Wide12x3.dims Wide12x3.wires D2642seed3_0 7 (validMask Wide12x3.dims) := chunk_verified (n:=7) Wide12x3.good Wide12x3.perm D2642v0 D2642ck7
theorem D2642split3_0 : Full Wide12x2.dims Wide12x2.wires D2642seed2_0 7 ∧ Full Wide12x2.dims Wide12x2.wires D2642seed2_1 7 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D2642v7
theorem D2642split2_0 : Full Wide12x1.dims Wide12x1.wires D2642seed1_0 7 ∧ Full Wide12x1.dims Wide12x1.wires D2642seed1_1 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2642split3_0.1
theorem D2642split2_1 : Full Wide12x1.dims Wide12x1.wires D2642seed1_2 7 ∧ Full Wide12x1.dims Wide12x1.wires D2642seed1_3 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2642split3_0.2
theorem D2642split1_0 : Full gs net Bench.D2642.init 7 ∧ Full gs net Bench.D2646.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2642split2_0.1
theorem D2642split1_1 : Full gs net Bench.D2647.init 7 ∧ Full gs net Bench.D2648.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2642split2_0.2
theorem D2642split1_2 : Full gs net Bench.D2667.init 7 ∧ Full gs net Bench.D2711.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2642split2_1.1
theorem D2642split1_3 : Full gs net Bench.D2826.init 7 ∧ Full gs net Bench.D2848.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2642split2_1.2
theorem Bench.D2642.result : Certified Bench.D2642.D2642.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2642.program_ok routing D2642split1_0.1
#print axioms Bench.D2642.result
theorem Bench.D2646.result : Certified Bench.D2646.D2646.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2646.program_ok routing D2642split1_0.2
#print axioms Bench.D2646.result
theorem Bench.D2647.result : Certified Bench.D2647.D2647.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2647.program_ok routing D2642split1_1.1
#print axioms Bench.D2647.result
theorem Bench.D2648.result : Certified Bench.D2648.D2648.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2648.program_ok routing D2642split1_1.2
#print axioms Bench.D2648.result
theorem Bench.D2667.result : Certified Bench.D2667.D2667.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2667.program_ok routing D2642split1_2.1
#print axioms Bench.D2667.result
theorem Bench.D2711.result : Certified Bench.D2711.D2711.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2711.program_ok routing D2642split1_2.2
#print axioms Bench.D2711.result
theorem Bench.D2826.result : Certified Bench.D2826.D2826.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2826.program_ok routing D2642split1_3.1
#print axioms Bench.D2826.result
theorem Bench.D2848.result : Certified Bench.D2848.D2848.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2848.program_ok routing D2642split1_3.2
#print axioms Bench.D2848.result
