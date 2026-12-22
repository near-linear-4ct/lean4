import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0391
namespace D0391
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 17), (2, 19), (3, 4), (3, 17), (4, 5), (4, 12), (4, 13), (4, 17), (5, 6), (5, 13), (6, 7), (6, 13), (6, 16), (7, 8), (7, 15), (7, 16), (8, 9), (8, 15), (9, 10), (9, 14), (9, 15), (10, 11), (10, 14), (10, 18), (11, 18), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 16), (14, 15), (14, 18), (15, 16), (17, 18), (17, 19), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [43, 44, 45], [[43, 44, 45]]⟩,
  ⟨[(1, 2)], 1, [7, 8], [[7, 8, 44]]⟩,
  ⟨[(1, 3)], 1, [46, 47], [[45, 46, 47]]⟩,
  ⟨[(1, 3)], 2, [3, 5], [[4, 5, 47], [3, 4, 8]]⟩,
  ⟨[(1, 4)], 1, [31, 32], [[31, 32, 46]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(1, 4)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(1, 4)], 1, [28, 30], [[28, 30, 31]]⟩,
  ⟨[], 1, [29, 41], [[29, 30, 41]]⟩,
  ⟨[(0, 5)], 2, [34, 37], [[37, 38, 43], [34, 38, 41]]⟩,
  ⟨[(0, 6)], 1, [25, 26], [[25, 26, 29]]⟩,
  ⟨[(5, 6)], 2, [27, 35], [[26, 27, 40], [34, 35, 40]]⟩,
  ⟨[], 1, [36, 42], [[35, 36, 42]]⟩,
  ⟨[(7, 8)], 1, [33, 39], [[33, 36, 39]]⟩,
  ⟨[(0, 9)], 2, [13, 14], [[12, 14, 37], [12, 13, 33]]⟩,
  ⟨[(2, 8)], 2, [6, 9], [[6, 7, 10], [9, 10, 14]]⟩,
  ⟨[(0, 9)], 1, [18, 19], [[18, 19, 39]]⟩,
  ⟨[(7, 9)], 2, [17, 21], [[17, 19, 22], [21, 22, 42]]⟩,
  ⟨[(6, 9)], 2, [20, 23], [[20, 21, 24], [23, 24, 27]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [11, 15], [[15, 16, 18], [11, 13, 16]]⟩,
  ⟨[(0, 1), (1, 3), (2, 8), (4, 9), (5, 10), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 8777, 76712521, 2263625, 559689, 137, 1116899913, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [20], [], [], [24], [], [7], [], [], [], [7, 8], [], [1], [], [0, 1], [], [], [], [4], [], [2], [], [], [2, 3], [], [15], [], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27], [10], [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14], [0, 1, 4, 5, 6, 10, 11, 12], [0, 1, 6, 10, 11], [7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 17, 18], [0, 1, 6], [2, 3, 13], [15, 18], [4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [24, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 24, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 23, 24, 25, 26, 27], [20, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0391


open D0391
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0391
namespace Bench.D0392
namespace D0392
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 18), (1, 19), (2, 3), (2, 19), (3, 4), (3, 12), (3, 19), (4, 5), (4, 12), (4, 16), (4, 20), (5, 6), (5, 20), (6, 7), (6, 13), (6, 20), (7, 8), (7, 13), (7, 14), (8, 9), (8, 14), (9, 10), (9, 14), (9, 15), (10, 11), (10, 15), (10, 17), (11, 17), (11, 18), (12, 16), (12, 17), (12, 19), (13, 14), (13, 16), (13, 20), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 20), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [25, 27, 29], [[25, 27, 29]]⟩,
  ⟨[(1, 2)], 1, [26, 39], [[26, 27, 39]]⟩,
  ⟨[], 1, [40, 41], [[39, 40, 41]]⟩,
  ⟨[(1, 3)], 2, [30, 43], [[29, 30, 42], [41, 42, 43]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 43]]⟩,
  ⟨[], 1, [35, 46], [[34, 35, 46]]⟩,
  ⟨[(3, 6)], 1, [28, 31], [[28, 30, 31]]⟩,
  ⟨[(3, 6)], 2, [32, 47], [[31, 32, 45], [45, 46, 47]]⟩,
  ⟨[(4, 7)], 1, [12, 13], [[12, 13, 33]]⟩,
  ⟨[(5, 8)], 2, [8, 10], [[8, 9, 12], [9, 10, 35]]⟩,
  ⟨[(1, 8)], 1, [36, 37], [[36, 37, 40]]⟩,
  ⟨[(5, 8)], 2, [14, 38], [[37, 38, 44], [13, 14, 44]]⟩,
  ⟨[(6, 9)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(4, 8)], 2, [0, 5], [[4, 5, 47], [0, 2, 4]]⟩,
  ⟨[(6, 9)], 1, [18, 19], [[18, 19, 38]]⟩,
  ⟨[(4, 9)], 2, [11, 15], [[15, 16, 19], [11, 14, 16]]⟩,
  ⟨[(4, 9), (5, 10)], 2, [17, 22], [[21, 22, 36], [17, 18, 21]]⟩,
  ⟨[(2, 9)], 2, [20, 23], [[20, 22, 24], [23, 24, 26]]⟩,
  ⟨[(1, 9), (6, 10)], 2, [3, 6], [[6, 7, 10], [3, 5, 7]]⟩,
  ⟨[(0, 8), (1, 9), (2, 10), (3, 7), (6, 10), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 297289, 4360521, 143821129, 8521, 1116899657, 4, 33, 16713],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [10], [], [], [1], [], [], [0, 1], [], [15], [], [], [], [7], [], [], [6, 7], [], [5], [], [], [2], [], [2, 3], [], [], [27], [], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [15, 17], [2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 17, 22, 23, 24, 25, 26, 27], [0, 1, 16], [4, 5], [6, 7, 8, 12, 13], [6, 7, 8], [2, 3, 26], [4, 5, 6, 7, 8, 12, 13, 14], [2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 25, 26], [23, 27], [2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 23, 24, 25, 26, 27], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27], [9, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0392


open D0392
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0392
namespace Bench.D0393
namespace D0393
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 16), (1, 2), (1, 14), (1, 16), (2, 3), (2, 14), (2, 18), (3, 4), (3, 18), (3, 20), (4, 5), (4, 20), (5, 6), (5, 15), (5, 19), (5, 20), (6, 7), (6, 15), (7, 8), (7, 13), (7, 15), (8, 9), (8, 13), (9, 10), (9, 12), (9, 13), (9, 17), (10, 11), (10, 17), (11, 16), (11, 17), (12, 13), (12, 17), (12, 18), (12, 19), (13, 15), (13, 19), (14, 16), (14, 17), (14, 18), (15, 19), (16, 17), (17, 18), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [7, 8, 41], [[7, 8, 41]]⟩,
  ⟨[], 1, [40, 44], [[40, 41, 44]]⟩,
  ⟨[(2, 3)], 1, [39, 43], [[39, 40, 43]]⟩,
  ⟨[(0, 4)], 2, [3, 5], [[3, 4, 7], [4, 5, 39]]⟩,
  ⟨[(1, 4)], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[], 1, [11, 46], [[10, 11, 46]]⟩,
  ⟨[], 1, [45, 47], [[45, 46, 47]]⟩,
  ⟨[(2, 7)], 2, [34, 36], [[34, 35, 44], [35, 36, 45]]⟩,
  ⟨[(2, 7)], 1, [16, 17], [[16, 17, 47]]⟩,
  ⟨[(2, 8)], 1, [33, 38], [[33, 36, 38]]⟩,
  ⟨[(7, 8)], 2, [15, 37], [[15, 16, 42], [37, 38, 42]]⟩,
  ⟨[(6, 8), (7, 9)], 2, [27, 28], [[26, 28, 34], [26, 27, 33]]⟩,
  ⟨[(2, 8), (5, 9)], 2, [9, 12], [[12, 13, 17], [9, 11, 13]]⟩,
  ⟨[(5, 9)], 1, [25, 30], [[25, 28, 30]]⟩,
  ⟨[(0, 9)], 2, [29, 31], [[29, 30, 32], [31, 32, 43]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(1, 9)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(7, 9)], 1, [21, 22], [[21, 22, 37]]⟩,
  ⟨[(2, 10)], 2, [20, 23], [[20, 21, 24], [23, 24, 27]]⟩,
  ⟨[(2, 9), (6, 10)], 2, [14, 18], [[18, 19, 22], [14, 15, 19]]⟩,
  ⟨[(0, 7), (1, 3), (2, 4), (3, 8), (4, 5), (5, 9), (6, 10), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[76829257, 2380361, 17, 37449, 4, 278155849, 265, 70217, 2121],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [5], [], [23], [], [], [22], [], [], [11], [], [], [], [10, 11], [], [1], [], [], [0, 1], [], [2], [], [], [2, 3], [], [], [9], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [7, 9], [2, 3, 13], [12], [0, 1, 2, 3, 4, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22], [0, 1, 2, 3, 4, 13, 14, 15, 16], [0, 1, 4], [0, 1, 4, 14, 15], [5, 24], [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27], [23, 27], [14], [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [10, 11, 17, 20, 21, 22], [21, 22], [10, 11, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0393


open D0393
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0393
namespace Bench.D0394
namespace D0394
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 14), (1, 20), (2, 3), (2, 14), (2, 15), (3, 4), (3, 15), (3, 18), (4, 5), (4, 16), (4, 18), (5, 6), (5, 16), (6, 7), (6, 12), (6, 16), (7, 8), (7, 12), (8, 9), (8, 12), (8, 17), (8, 19), (9, 10), (9, 13), (9, 19), (10, 11), (10, 13), (11, 13), (11, 20), (12, 16), (12, 17), (13, 14), (13, 15), (13, 19), (13, 20), (14, 15), (14, 20), (15, 17), (15, 18), (15, 19), (16, 17), (16, 18), (17, 18), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [41, 42, 46], [[41, 42, 46]]⟩,
  ⟨[], 1, [44, 45], [[44, 45, 46]]⟩,
  ⟨[], 1, [13, 14], [[13, 14, 45]]⟩,
  ⟨[(1, 3)], 2, [9, 10], [[10, 11, 42], [9, 11, 14]]⟩,
  ⟨[(0, 4)], 1, [43, 47], [[41, 43, 47]]⟩,
  ⟨[(4, 5)], 1, [36, 37], [[36, 37, 43]]⟩,
  ⟨[(0, 6)], 1, [6, 8], [[6, 8, 10]]⟩,
  ⟨[(5, 6)], 2, [7, 35], [[7, 8, 39], [35, 36, 39]]⟩,
  ⟨[], 1, [38, 40], [[35, 38, 40]]⟩,
  ⟨[(6, 7)], 2, [3, 5], [[4, 5, 40], [3, 4, 7]]⟩,
  ⟨[(2, 8)], 1, [33, 34], [[33, 34, 44]]⟩,
  ⟨[(4, 8)], 2, [23, 25], [[23, 24, 34], [24, 25, 47]]⟩,
  ⟨[(0, 8)], 2, [22, 27], [[22, 25, 28], [27, 28, 37]]⟩,
  ⟨[(6, 9)], 1, [31, 32], [[31, 32, 38]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(2, 9)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 8), (6, 9)], 2, [26, 29], [[26, 27, 30], [29, 30, 31]]⟩,
  ⟨[(1, 9)], 1, [12, 16], [[12, 13, 16]]⟩,
  ⟨[(4, 9)], 2, [15, 18], [[18, 19, 33], [15, 16, 19]]⟩,
  ⟨[(0, 9)], 2, [17, 20], [[20, 21, 23], [17, 18, 21]]⟩,
  ⟨[(0, 6), (1, 7), (2, 5), (5, 6), (6, 9), (7, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[299593, 139629129, 17, 265, 8777, 17994313, 2121, 34771529, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [7], [], [16], [], [], [20], [], [], [], [24], [], [4], [], [], [3, 4], [], [1], [], [0, 1], [], [], [], [], [10], [], [5], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4], [0, 1, 12], [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 20, 21, 22, 23, 24, 25, 26, 27], [10, 11], [0, 1, 2, 3, 4, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [16, 18], [7, 15], [0, 1, 2, 3, 4, 12, 14, 20, 23, 24, 25, 26, 27], [20, 23], [0, 1, 2, 3, 4, 12, 13, 14, 20, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 12, 14], [24, 25], [0, 1, 2, 3, 4, 12, 14, 24, 25, 26], [13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0394


open D0394
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0394
namespace Bench.D0400
namespace D0400
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 13), (1, 2), (1, 13), (1, 14), (2, 3), (2, 14), (3, 4), (3, 14), (3, 20), (3, 21), (4, 5), (4, 15), (4, 20), (5, 6), (5, 15), (6, 7), (6, 12), (6, 15), (6, 16), (7, 8), (7, 16), (8, 9), (8, 16), (8, 17), (9, 10), (9, 17), (10, 11), (10, 17), (10, 18), (11, 12), (11, 13), (11, 18), (12, 13), (12, 15), (12, 16), (12, 18), (12, 19), (13, 14), (13, 19), (13, 21), (14, 21), (15, 19), (15, 20), (16, 17), (16, 18), (17, 18), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 38, 40], [[34, 38, 40]]⟩,
  ⟨[(1, 2)], 1, [35, 43], [[35, 38, 43]]⟩,
  ⟨[(2, 3)], 1, [18, 19], [[18, 19, 35]]⟩,
  ⟨[(0, 4)], 1, [31, 32], [[31, 32, 34]]⟩,
  ⟨[(3, 5)], 1, [20, 36], [[18, 20, 36]]⟩,
  ⟨[(4, 5)], 2, [33, 46], [[31, 33, 37], [36, 37, 46]]⟩,
  ⟨[(2, 6)], 1, [44, 48], [[43, 44, 48]]⟩,
  ⟨[(1, 6)], 2, [41, 50], [[48, 49, 50], [40, 41, 49]]⟩,
  ⟨[(5, 7)], 1, [28, 30], [[28, 30, 33]]⟩,
  ⟨[(2, 7)], 2, [29, 45], [[45, 46, 47], [29, 30, 47]]⟩,
  ⟨[(0, 8)], 1, [15, 16], [[15, 16, 19]]⟩,
  ⟨[(1, 8)], 2, [12, 14], [[13, 14, 44], [12, 13, 16]]⟩,
  ⟨[(5, 8)], 2, [8, 11], [[8, 10, 14], [10, 11, 50]]⟩,
  ⟨[(6, 8)], 2, [9, 39], [[39, 41, 42], [9, 11, 42]]⟩,
  ⟨[(3, 9)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(3, 8)], 2, [0, 5], [[0, 2, 4], [4, 5, 39]]⟩,
  ⟨[(7, 9)], 1, [26, 27], [[26, 27, 29]]⟩,
  ⟨[(0, 9)], 2, [23, 24], [[23, 25, 27], [24, 25, 45]]⟩,
  ⟨[(3, 9), (7, 10)], 2, [3, 6], [[3, 5, 7], [6, 7, 9]]⟩,
  ⟨[(4, 9), (7, 10)], 2, [17, 21], [[21, 22, 24], [17, 20, 22]]⟩,
  ⟨[(0, 8), (1, 4), (2, 7), (3, 6), (4, 5), (6, 9), (7, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[299337, 4, 33, 8521, 1085769, 35819849, 1151504713, 274878206281, 1097, 2121],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [7], [], [], [2], [], [2, 3], [], [], [], [], [12], [], [15], [], [], [15, 16], [], [], [1], [], [0, 1], [], [], [4], [], [4, 6], [], [0, 1, 4, 5, 6, 17, 18, 19, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [19], [2, 3, 7, 8, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 27, 28, 29], [15, 16, 27], [25], [0, 1, 4, 5, 6, 17, 18, 24, 25], [], [7, 8], [2, 3, 7, 8, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 27, 28], [2, 3, 7, 8, 10, 11], [2, 3, 11], [15, 16, 27, 28], [12, 14], [0, 1, 5], [0, 1, 4, 5, 6, 17, 18], [4, 6, 18], [12, 14, 15, 16, 22, 27, 28], [12, 13, 14, 15, 16, 20, 22, 27, 28], [13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0400


open D0400
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0400
namespace Bench.D0402
namespace D0402
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 19), (1, 21), (2, 3), (2, 19), (3, 4), (3, 12), (3, 19), (4, 5), (4, 12), (4, 14), (5, 6), (5, 14), (6, 7), (6, 14), (6, 15), (7, 8), (7, 13), (7, 15), (7, 18), (8, 9), (8, 18), (8, 20), (9, 10), (9, 20), (10, 11), (10, 16), (10, 17), (10, 20), (11, 17), (11, 21), (12, 13), (12, 14), (12, 15), (12, 17), (12, 19), (13, 15), (13, 16), (13, 17), (13, 18), (14, 15), (16, 17), (16, 18), (16, 20), (17, 19), (17, 21), (18, 20), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 33], [[1, 2, 33]]⟩,
  ⟨[], 1, [32, 48], [[32, 33, 48]]⟩,
  ⟨[], 1, [47, 50], [[47, 48, 50]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 50], [0, 2, 5]]⟩,
  ⟨[(1, 3)], 1, [28, 30], [[28, 30, 32]]⟩,
  ⟨[], 1, [29, 44], [[29, 30, 44]]⟩,
  ⟨[(4, 5)], 1, [31, 46], [[29, 31, 46]]⟩,
  ⟨[(4, 6)], 1, [40, 41], [[40, 41, 44]]⟩,
  ⟨[(4, 7)], 2, [42, 49], [[45, 46, 49], [40, 42, 45]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 49]]⟩,
  ⟨[(6, 8)], 2, [19, 20], [[19, 22, 24], [20, 22, 42]]⟩,
  ⟨[], 1, [21, 39], [[20, 21, 39]]⟩,
  ⟨[(4, 8)], 2, [36, 37], [[34, 36, 39], [34, 37, 41]]⟩,
  ⟨[(0, 8)], 2, [38], [[37, 38, 47]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 38]]⟩,
  ⟨[(1, 8)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(5, 8), (6, 9)], 2, [23, 26], [[23, 25, 27], [26, 27, 31]]⟩,
  ⟨[(1, 9)], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(0, 9)], 2, [13, 43], [[12, 13, 35], [35, 36, 43]]⟩,
  ⟨[(4, 9)], 2, [16, 17], [[16, 18, 21], [17, 18, 43]]⟩,
  ⟨[(4, 9)], 2, [11, 14], [[11, 13, 15], [14, 15, 17]]⟩,
  ⟨[(0, 2), (1, 5), (2, 6), (3, 6), (4, 9), (5, 10), (6, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 1132873, 8521, 280905, 612976969, 1149847881, 4278601, 17, 34163017, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [26], [], [10], [], [], [9, 10], [], [6], [], [], [0], [], [0, 1], [], [], [], [2], [], [], [16], [], [], [7], [], [], [], [7, 8], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [0, 1, 2, 3, 4, 5, 6, 13, 15], [4, 6], [0, 1, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [9, 10, 11], [2, 15], [7, 8, 16, 17, 18, 19, 20, 22], [7, 8, 16, 17, 18, 19, 20, 21, 22, 23], [17], [0, 1, 3], [23], [7, 8, 16, 18, 19, 22], [7, 8, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27], [16, 18], [25, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0402


open D0402
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0402
namespace Bench.D0403
namespace D0403
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 14), (1, 17), (2, 3), (2, 14), (3, 4), (3, 13), (3, 14), (3, 19), (4, 5), (4, 19), (4, 21), (5, 6), (5, 21), (6, 7), (6, 20), (6, 21), (7, 8), (7, 12), (7, 13), (7, 20), (8, 9), (8, 12), (9, 10), (9, 12), (9, 18), (10, 11), (10, 16), (10, 18), (11, 16), (11, 17), (12, 13), (12, 15), (12, 18), (13, 14), (13, 15), (13, 19), (13, 20), (14, 15), (14, 16), (14, 17), (15, 16), (15, 18), (16, 17), (16, 18), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [41, 42, 44], [[41, 42, 44]]⟩,
  ⟨[], 1, [45, 47], [[44, 45, 47]]⟩,
  ⟨[(0, 3)], 1, [37, 38], [[37, 38, 41]]⟩,
  ⟨[(2, 3)], 2, [34, 36], [[35, 36, 45], [34, 35, 38]]⟩,
  ⟨[(1, 4)], 1, [43, 46], [[42, 43, 46]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 46]]⟩,
  ⟨[], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(4, 5)], 2, [0, 4], [[0, 2, 5], [4, 5, 43]]⟩,
  ⟨[(2, 6)], 1, [9, 10], [[9, 10, 37]]⟩,
  ⟨[(6, 7)], 1, [11, 39], [[9, 11, 39]]⟩,
  ⟨[], 1, [40, 48], [[39, 40, 48]]⟩,
  ⟨[(3, 9)], 2, [21, 23], [[22, 23, 40], [21, 22, 34]]⟩,
  ⟨[(0, 8), (4, 9)], 2, [29, 31], [[30, 31, 47], [29, 30, 32]]⟩,
  ⟨[(3, 9)], 1, [49, 50], [[48, 49, 50]]⟩,
  ⟨[(7, 10)], 2, [8, 14], [[8, 11, 13], [13, 14, 49]]⟩,
  ⟨[(1, 9), (3, 10)], 2, [26, 27], [[27, 28, 36], [26, 28, 31]]⟩,
  ⟨[(0, 9)], 2, [20, 24], [[20, 21, 25], [24, 25, 27]]⟩,
  ⟨[(4, 9), (7, 10)], 2, [17, 19], [[18, 19, 50], [17, 18, 23]]⟩,
  ⟨[(2, 9), (6, 10)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(3, 9), (6, 10)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(0, 5), (1, 3), (2, 6), (4, 9), (5, 10), (7, 9), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2265417, 585, 17, 34362003785, 1158844745, 4, 286429513, 2121, 299337, 16713],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [20], [], [3], [], [], [2, 3], [], [], [10], [], [], [0], [], [], [0, 1], [], [], [0, 1, 4, 5, 10, 11, 12, 15, 17, 18], [5], [], [6], [], [6, 7], [], [], [], [9], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29], [0, 1, 4, 5, 10, 11, 12, 15, 16, 17, 18], [], [6, 7, 8], [2, 3, 19], [0, 1, 4, 5, 10, 11, 12, 15, 16, 17, 18, 26], [18], [0, 1, 4, 10, 11, 12, 17, 18], [0, 1, 2, 3, 4, 5, 10, 11, 12, 15, 16, 17, 18, 19, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 25, 26, 27, 28, 29], [20, 21], [6, 7, 8, 9, 13, 25, 28], [6, 7, 8, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29], [9, 13], [0, 1, 4, 10, 11, 12], [10, 11], [0, 1, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0403


open D0403
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0403
namespace Bench.D0404
namespace D0404
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 15), (1, 21), (2, 3), (2, 15), (2, 17), (2, 18), (3, 4), (3, 17), (4, 5), (4, 16), (4, 17), (5, 6), (5, 16), (6, 7), (6, 14), (6, 16), (7, 8), (7, 12), (7, 14), (8, 9), (8, 12), (8, 13), (9, 10), (9, 13), (9, 18), (9, 19), (10, 11), (10, 19), (11, 19), (11, 21), (12, 13), (12, 14), (12, 20), (13, 18), (13, 20), (14, 16), (14, 17), (14, 20), (15, 18), (15, 19), (15, 21), (16, 17), (17, 18), (17, 20), (18, 19), (18, 20), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [24, 25, 34], [[24, 25, 34]]⟩,
  ⟨[], 1, [36, 38], [[34, 36, 38]]⟩,
  ⟨[(0, 3)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[(2, 3)], 2, [22, 41], [[35, 36, 41], [21, 22, 35]]⟩,
  ⟨[(1, 4)], 1, [23, 27], [[23, 25, 27]]⟩,
  ⟨[(0, 4)], 2, [28, 49], [[27, 28, 37], [37, 38, 49]]⟩,
  ⟨[(1, 4)], 2, [40, 46], [[46, 47, 49], [40, 41, 47]]⟩,
  ⟨[], 0, [2, 33], [[1, 2, 33]]⟩,
  ⟨[], 1, [32, 50], [[32, 33, 50]]⟩,
  ⟨[], 1, [43, 44], [[43, 44, 50]]⟩,
  ⟨[(6, 8)], 2, [0, 4], [[4, 5, 44], [0, 2, 5]]⟩,
  ⟨[(1, 8), (6, 9)], 2, [29, 42], [[28, 29, 48], [42, 43, 48]]⟩,
  ⟨[(5, 8)], 2, [7, 8], [[7, 9, 42], [8, 9, 46]]⟩,
  ⟨[(5, 8), (7, 9)], 2, [26, 30], [[30, 31, 32], [26, 29, 31]]⟩,
  ⟨[(5, 8), (6, 9)], 2, [3], [[3, 4, 7]]⟩,
  ⟨[(4, 8)], 1, [39, 45], [[39, 40, 45]]⟩,
  ⟨[], 1, [13, 14], [[13, 14, 45]]⟩,
  ⟨[(7, 9)], 2, [6, 10], [[10, 11, 14], [6, 8, 11]]⟩,
  ⟨[(3, 9), (8, 10)], 2, [17, 19], [[17, 18, 22], [18, 19, 39]]⟩,
  ⟨[(7, 9)], 2, [12, 15], [[12, 13, 16], [15, 16, 19]]⟩,
  ⟨[(0, 1), (1, 4), (2, 3), (3, 8), (4, 9), (5, 10), (6, 7), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2266185, 34772041, 300105, 17, 9289, 265, 521, 546477129, 68721742921, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [16], [], [8], [], [], [], [5], [], [], [4, 5], [], [0], [], [], [0, 1], [], [], [2], [], [27], [], [], [24], [0, 1, 2, 3, 4, 5, 6, 7, 12, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [10], [9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [27, 29], [2, 26], [], [0, 1, 2, 3, 4, 5, 6, 7, 12, 20, 21, 23, 25, 26, 27, 28, 29], [27, 28, 29], [0, 1, 3], [0, 1, 3, 4, 5, 6, 7], [2, 25, 26], [8, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [15, 16], [4, 5, 6], [12], [0, 1, 2, 3, 4, 5, 6, 7, 21, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 12, 20, 21, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0404


open D0404
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0404
noncomputable def D0391seed1_0 := weave 18 Bench.D0391.init Bench.D0392.init
noncomputable def D0391seed1_1 := weave 18 Bench.D0393.init Bench.D0394.init
noncomputable def D0391seed1_2 := weave 18 Bench.D0400.init Bench.D0402.init
noncomputable def D0391seed1_3 := weave 18 Bench.D0403.init Bench.D0404.init
noncomputable def D0391seed2_0 := weave 19 D0391seed1_0 D0391seed1_1
noncomputable def D0391seed2_1 := weave 19 D0391seed1_2 D0391seed1_3
noncomputable def D0391seed3_0 := weave 20 D0391seed2_0 D0391seed2_1
theorem D0391v0 : Verified Wide12x3.dims Wide12x3.wires D0391seed3_0 0 D0391seed3_0 := start _ _ _
theorem D0391ck8 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 8 D0391seed3_0 = true := by decide +kernel
theorem D0391v8 : Verified Wide12x3.dims Wide12x3.wires D0391seed3_0 8 (validMask Wide12x3.dims) := chunk_verified (n:=8) Wide12x3.good Wide12x3.perm D0391v0 D0391ck8
theorem D0391split3_0 : Full Wide12x2.dims Wide12x2.wires D0391seed2_0 8 ∧ Full Wide12x2.dims Wide12x2.wires D0391seed2_1 8 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0391v8
theorem D0391split2_0 : Full Wide12x1.dims Wide12x1.wires D0391seed1_0 8 ∧ Full Wide12x1.dims Wide12x1.wires D0391seed1_1 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0391split3_0.1
theorem D0391split2_1 : Full Wide12x1.dims Wide12x1.wires D0391seed1_2 8 ∧ Full Wide12x1.dims Wide12x1.wires D0391seed1_3 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0391split3_0.2
theorem D0391split1_0 : Full gs net Bench.D0391.init 8 ∧ Full gs net Bench.D0392.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0391split2_0.1
theorem D0391split1_1 : Full gs net Bench.D0393.init 8 ∧ Full gs net Bench.D0394.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0391split2_0.2
theorem D0391split1_2 : Full gs net Bench.D0400.init 8 ∧ Full gs net Bench.D0402.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0391split2_1.1
theorem D0391split1_3 : Full gs net Bench.D0403.init 8 ∧ Full gs net Bench.D0404.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0391split2_1.2
theorem Bench.D0391.result : Certified Bench.D0391.D0391.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0391.program_ok routing D0391split1_0.1
#print axioms Bench.D0391.result
theorem Bench.D0392.result : Certified Bench.D0392.D0392.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0392.program_ok routing D0391split1_0.2
#print axioms Bench.D0392.result
theorem Bench.D0393.result : Certified Bench.D0393.D0393.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0393.program_ok routing D0391split1_1.1
#print axioms Bench.D0393.result
theorem Bench.D0394.result : Certified Bench.D0394.D0394.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0394.program_ok routing D0391split1_1.2
#print axioms Bench.D0394.result
theorem Bench.D0400.result : Certified Bench.D0400.D0400.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0400.program_ok routing D0391split1_2.1
#print axioms Bench.D0400.result
theorem Bench.D0402.result : Certified Bench.D0402.D0402.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0402.program_ok routing D0391split1_2.2
#print axioms Bench.D0402.result
theorem Bench.D0403.result : Certified Bench.D0403.D0403.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0403.program_ok routing D0391split1_3.1
#print axioms Bench.D0403.result
theorem Bench.D0404.result : Certified Bench.D0404.D0404.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0404.program_ok routing D0391split1_3.2
#print axioms Bench.D0404.result
