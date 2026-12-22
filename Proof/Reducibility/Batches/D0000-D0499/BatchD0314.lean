import Wide11x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D0314
namespace D0314
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 14), (1, 2), (1, 14), (1, 18), (2, 3), (2, 16), (2, 18), (3, 4), (3, 15), (3, 16), (4, 5), (4, 15), (5, 6), (5, 11), (5, 15), (6, 7), (6, 11), (6, 13), (7, 8), (7, 13), (8, 9), (8, 12), (8, 13), (9, 10), (9, 12), (10, 12), (10, 14), (11, 12), (11, 13), (11, 14), (11, 15), (11, 17), (12, 13), (12, 14), (14, 17), (14, 18), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [40, 41, 42], [[40, 41, 42]]⟩,
  ⟨[(1, 2)], 1, [7, 8], [[7, 8, 41]]⟩,
  ⟨[(0, 3)], 1, [38, 39], [[38, 39, 40]]⟩,
  ⟨[(2, 4)], 2, [6, 10], [[10, 11, 38], [6, 7, 11]]⟩,
  ⟨[(1, 4)], 1, [36, 37], [[36, 37, 42]]⟩,
  ⟨[(2, 5)], 2, [31, 32], [[31, 33, 36], [32, 33, 39]]⟩,
  ⟨[(4, 5)], 1, [29, 35], [[29, 31, 35]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 35]]⟩,
  ⟨[], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(2, 6)], 2, [0, 5], [[4, 5, 37], [0, 2, 4]]⟩,
  ⟨[(0, 6)], 2, [3], [[3, 5, 8]]⟩,
  ⟨[(4, 6)], 1, [15, 16], [[15, 16, 32]]⟩,
  ⟨[(1, 6)], 2, [9, 12], [[9, 10, 13], [12, 13, 16]]⟩,
  ⟨[(1, 7)], 1, [14, 18], [[14, 15, 18]]⟩,
  ⟨[(5, 7)], 2, [19, 34], [[18, 19, 30], [29, 30, 34]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 34]]⟩,
  ⟨[(2, 9)], 2, [22, 25], [[25, 26, 27], [22, 23, 26]]⟩,
  ⟨[(2, 8), (7, 9)], 2, [17, 20], [[20, 21, 24], [17, 19, 21]]⟩,
  ⟨[(1, 4), (2, 3), (3, 6), (6, 8), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37449, 9589321, 545353, 4, 1097, 137, 8589972041, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [13], [], [], [], [11], [], [], [21], [], [8], [], [], [8, 9], [], [7], [], [], [1], [], [], [0, 1], [], [3], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 4, 5, 6, 7], [5, 7], [8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24], [8, 9, 10], [], [0, 1, 4], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24], [8, 9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24], [12, 13], [20, 21], [8, 9, 10, 18], [8, 9, 10, 18, 20, 21, 22], [11, 23], [8, 9, 10, 11, 18, 20, 21, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0314


open D0314
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0314
namespace Bench.D1575
namespace D1575
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 15), (2, 17), (3, 4), (3, 15), (4, 5), (4, 12), (4, 15), (4, 16), (5, 6), (5, 16), (6, 7), (6, 14), (6, 16), (7, 8), (7, 13), (7, 14), (8, 9), (8, 13), (9, 10), (9, 11), (9, 13), (10, 11), (10, 12), (10, 18), (11, 12), (11, 13), (11, 14), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 16), (15, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 30], [[1, 2, 30]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 42], [[4, 5, 42]]⟩,
  ⟨[(0, 2)], 2, [29, 37], [[37, 38, 42], [29, 30, 38]]⟩,
  ⟨[(0, 3)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(0, 3)], 2, [7, 35], [[7, 8, 41], [35, 37, 41]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 35]]⟩,
  ⟨[(3, 4)], 2, [6, 9], [[9, 10, 13], [6, 7, 10]]⟩,
  ⟨[(2, 5)], 1, [28, 31], [[28, 29, 31]]⟩,
  ⟨[], 1, [33, 34], [[31, 33, 34]]⟩,
  ⟨[(3, 6)], 2, [14, 40], [[12, 14, 36], [34, 36, 40]]⟩,
  ⟨[(3, 7)], 1, [32, 39], [[32, 33, 39]]⟩,
  ⟨[(3, 8)], 1, [18, 19], [[18, 19, 40]]⟩,
  ⟨[(3, 9)], 2, [17, 21], [[17, 18, 22], [21, 22, 39]]⟩,
  ⟨[(3, 8), (6, 9)], 2, [11, 15], [[15, 16, 19], [11, 14, 16]]⟩,
  ⟨[(5, 8), (7, 9)], 2, [25, 27], [[26, 27, 32], [25, 26, 28]]⟩,
  ⟨[(6, 8)], 2, [20, 23], [[23, 24, 27], [20, 21, 24]]⟩,
  ⟨[(0, 1), (2, 4), (3, 4), (4, 5), (5, 7), (6, 7), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[76712521, 4681, 2263625, 297545, 137, 16969, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [23], [], [], [19], [], [15], [], [], [14, 15], [], [], [5], [], [], [4, 5], [], [], [6], [], [1], [], [], [0, 1], [3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2], [0, 1, 2, 6, 7, 9], [4, 5, 8, 10, 11], [14, 15, 16], [10], [14, 15, 16, 17, 18, 19], [14, 15, 16, 17, 18, 19, 20, 22, 23], [6, 7], [4, 5, 8], [17, 19], [22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1575


open D1575
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1575
namespace Bench.D1577
namespace D1577
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 11), (2, 17), (3, 4), (3, 11), (4, 5), (4, 11), (4, 12), (4, 15), (5, 6), (5, 13), (5, 15), (6, 7), (6, 13), (7, 8), (7, 13), (7, 14), (8, 9), (8, 12), (8, 14), (8, 18), (9, 10), (9, 18), (10, 16), (10, 18), (10, 19), (11, 12), (11, 17), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 15), (14, 15), (16, 17), (16, 18), (16, 19), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [42, 44, 45], [[42, 44, 45]]⟩,
  ⟨[(0, 2)], 1, [36, 37], [[36, 37, 42]]⟩,
  ⟨[(1, 3)], 1, [29, 31], [[29, 31, 44]]⟩,
  ⟨[(2, 4)], 2, [30, 38], [[36, 38, 43], [29, 30, 43]]⟩,
  ⟨[(1, 4)], 1, [32, 33], [[32, 33, 37]]⟩,
  ⟨[(0, 5)], 1, [4, 5], [[4, 5, 45]]⟩,
  ⟨[(0, 6)], 2, [3, 7], [[3, 4, 8], [7, 8, 33]]⟩,
  ⟨[(2, 6)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(0, 5)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(4, 5)], 1, [12, 13], [[12, 13, 32]]⟩,
  ⟨[(2, 6)], 2, [6, 9], [[6, 7, 10], [9, 10, 12]]⟩,
  ⟨[(1, 6)], 1, [24, 26], [[24, 26, 38]]⟩,
  ⟨[(2, 7)], 1, [14, 35], [[13, 14, 35]]⟩,
  ⟨[(6, 7)], 2, [25, 41], [[34, 35, 41], [24, 25, 34]]⟩,
  ⟨[(2, 7), (3, 8)], 2, [23, 27], [[27, 28, 30], [23, 26, 28]]⟩,
  ⟨[(3, 8)], 1, [39, 40], [[39, 40, 41]]⟩,
  ⟨[(6, 8)], 2, [11, 16], [[16, 17, 40], [11, 14, 17]]⟩,
  ⟨[(2, 8), (6, 9)], 2, [20, 21], [[20, 22, 25], [21, 22, 39]]⟩,
  ⟨[(6, 8)], 2, [15, 18], [[18, 19, 21], [15, 16, 19]]⟩,
  ⟨[(0, 4), (1, 4), (2, 5), (3, 4), (4, 5), (5, 8), (6, 9), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 8777, 68169, 4491849, 16969, 680823369, 17, 68454985, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [16], [], [], [18], [], [13], [], [13, 14], [], [], [], [], [5], [], [1], [], [0, 1], [], [], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11], [2], [], [], [8], [], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26], [13, 14, 15], [18, 19], [0, 1, 3, 4, 5, 6, 9, 11], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22, 23], [13, 14, 15, 18, 19, 21], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12], [0, 1, 3], [4, 5], [0, 1, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 21, 22, 23, 25], [7, 8, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 26], [16, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1577


open D1577
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1577
namespace Bench.D1578
namespace D1578
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 19), (1, 2), (1, 14), (1, 17), (1, 19), (2, 3), (2, 15), (2, 17), (3, 4), (3, 15), (4, 5), (4, 15), (4, 16), (4, 18), (5, 6), (5, 12), (5, 18), (6, 7), (6, 12), (7, 8), (7, 12), (7, 13), (8, 9), (8, 11), (8, 13), (8, 16), (9, 10), (9, 11), (10, 11), (10, 19), (11, 14), (11, 16), (11, 19), (12, 13), (12, 18), (13, 16), (13, 18), (14, 16), (14, 17), (14, 19), (15, 16), (15, 17), (16, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 34], [[30, 31, 34]]⟩,
  ⟨[], 1, [32, 41], [[32, 34, 41]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 6, 41], [0, 2, 6]]⟩,
  ⟨[], 1, [5, 40], [[4, 5, 40]]⟩,
  ⟨[], 1, [39, 44], [[39, 40, 44]]⟩,
  ⟨[], 1, [42, 43], [[42, 43, 44]]⟩,
  ⟨[(3, 5)], 2, [3, 8], [[8, 9, 43], [3, 5, 9]]⟩,
  ⟨[(0, 5), (4, 6)], 2, [33], [[32, 33, 39]]⟩,
  ⟨[], 1, [25, 27], [[25, 27, 33]]⟩,
  ⟨[(1, 6)], 2, [24, 28], [[24, 25, 29], [28, 29, 30]]⟩,
  ⟨[(3, 6)], 1, [13, 14], [[13, 14, 42]]⟩,
  ⟨[(4, 7)], 2, [7, 10], [[10, 11, 13], [7, 8, 11]]⟩,
  ⟨[(1, 7)], 1, [26, 37], [[26, 27, 37]]⟩,
  ⟨[(4, 7)], 2, [15, 38], [[37, 38, 45], [14, 15, 45]]⟩,
  ⟨[(7, 8)], 1, [12, 18], [[12, 15, 18]]⟩,
  ⟨[(7, 8)], 2, [17, 35], [[17, 18, 36], [35, 36, 38]]⟩,
  ⟨[(4, 8)], 2, [21, 22], [[21, 23, 26], [22, 23, 35]]⟩,
  ⟨[(4, 8)], 2, [16, 19], [[19, 20, 22], [16, 17, 20]]⟩,
  ⟨[(0, 2), (1, 2), (2, 6), (3, 6), (4, 7), (5, 8), (6, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[36246665, 136329, 8983689, 17, 265, 17545, 33, 33929, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [], [23], [], [], [18], [], [11], [], [10, 11], [], [], [], [], [6], [], [1], [], [0, 1], [], [], [], [2], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [], [13], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 3], [4, 6], [0, 1, 3, 4, 5, 6, 7, 8], [0, 1, 3, 4, 5, 6], [10, 11, 12, 17, 18, 19, 20, 21], [21], [22, 23], [10, 11, 12], [17, 18], [10, 11, 12, 17, 18, 19], [8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1578


open D1578
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1578
namespace Bench.D1592
namespace D1592
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 13), (1, 18), (2, 3), (2, 11), (2, 13), (3, 4), (3, 11), (4, 5), (4, 11), (4, 15), (5, 6), (5, 15), (6, 7), (6, 15), (6, 16), (6, 17), (7, 8), (7, 12), (7, 17), (8, 9), (8, 12), (9, 10), (9, 12), (9, 14), (10, 14), (10, 18), (11, 13), (11, 15), (11, 16), (12, 13), (12, 14), (12, 17), (13, 14), (13, 16), (13, 17), (13, 18), (14, 18), (15, 16), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 39], [[4, 5, 39]]⟩,
  ⟨[(0, 2)], 2, [28, 36], [[36, 39, 40], [28, 29, 40]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 36]]⟩,
  ⟨[(2, 3)], 2, [25, 26], [[25, 27, 28], [26, 27, 34]]⟩,
  ⟨[(2, 4)], 1, [35, 38], [[33, 35, 38]]⟩,
  ⟨[], 1, [37, 42], [[37, 38, 42]]⟩,
  ⟨[(4, 6)], 1, [21, 22], [[21, 22, 35]]⟩,
  ⟨[(4, 6)], 2, [16, 18], [[18, 19, 42], [16, 19, 22]]⟩,
  ⟨[], 1, [17, 41], [[17, 18, 41]]⟩,
  ⟨[(5, 7)], 2, [30, 31], [[31, 32, 41], [30, 32, 37]]⟩,
  ⟨[(0, 8)], 2, [3, 7], [[7, 8, 30], [3, 4, 8]]⟩,
  ⟨[(2, 7), (4, 8)], 2, [20, 23], [[20, 21, 24], [23, 24, 26]]⟩,
  ⟨[(5, 8)], 1, [14, 15], [[14, 15, 17]]⟩,
  ⟨[(0, 8)], 2, [11, 12], [[12, 13, 31], [11, 13, 15]]⟩,
  ⟨[(4, 8)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(0, 1), (1, 2), (2, 8), (3, 9), (5, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 2181705, 17, 143739465, 8777, 281161, 543305, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [23], [], [], [8], [], [1], [], [0, 1], [], [], [3], [], [3, 4], [], [], [], [], [13], [], [5], [], [5, 6], [], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [7, 8], [0, 1, 2], [0, 1, 2, 3, 4, 9, 11], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [5, 6, 18], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 15], [22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23], [3, 4, 11], [12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1592


open D1592
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1592
namespace Bench.D1596
namespace D1596
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 13), (1, 16), (1, 18), (2, 3), (2, 16), (3, 4), (3, 15), (3, 16), (4, 5), (4, 15), (5, 6), (5, 11), (5, 15), (6, 7), (6, 11), (6, 17), (7, 8), (7, 14), (7, 17), (8, 9), (8, 12), (8, 14), (9, 10), (9, 12), (10, 12), (10, 18), (11, 15), (11, 16), (11, 17), (12, 13), (12, 14), (12, 18), (13, 14), (13, 16), (13, 18), (14, 16), (14, 17), (15, 16), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 35, 38], [[33, 35, 38]]⟩,
  ⟨[(0, 2)], 1, [34, 36], [[33, 34, 36]]⟩,
  ⟨[(1, 3)], 1, [28, 29], [[28, 29, 35]]⟩,
  ⟨[(2, 4)], 1, [24, 25], [[24, 25, 34]]⟩,
  ⟨[(3, 5)], 2, [23, 26], [[23, 24, 27], [26, 27, 28]]⟩,
  ⟨[(3, 5)], 1, [20, 21], [[20, 21, 25]]⟩,
  ⟨[], 1, [22, 40], [[21, 22, 40]]⟩,
  ⟨[(1, 6)], 2, [37, 42], [[36, 37, 39], [39, 40, 42]]⟩,
  ⟨[(2, 7)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(0, 6)], 2, [0, 4], [[0, 2, 6], [4, 6, 38]]⟩,
  ⟨[(2, 7)], 1, [31, 32], [[31, 32, 42]]⟩,
  ⟨[(1, 7)], 2, [17, 18], [[18, 19, 32], [17, 19, 22]]⟩,
  ⟨[(0, 7), (2, 8)], 2, [5], [[4, 5, 37]]⟩,
  ⟨[(2, 7)], 1, [14, 15], [[14, 15, 18]]⟩,
  ⟨[(1, 7)], 2, [16, 41], [[15, 16, 30], [30, 31, 41]]⟩,
  ⟨[], 1, [10, 11], [[10, 11, 41]]⟩,
  ⟨[(2, 8)], 2, [3, 7], [[7, 8, 11], [3, 5, 8]]⟩,
  ⟨[(2, 8), (7, 9)], 2, [9, 12], [[12, 13, 16], [9, 10, 13]]⟩,
  ⟨[(0, 6), (1, 2), (2, 7), (3, 8), (4, 9), (5, 7), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37513, 17977993, 17, 2249353, 1161, 33, 545417, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [], [12], [], [3], [], [], [2, 3], [], [1], [], [], [0, 1], [], [7], [], [], [], [10], [], [], [18], [], [19], [19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 5], [0, 1, 2, 3, 4, 5, 6], [7, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 21, 23], [18, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 21, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17], [8], [12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 16, 17], [10, 17], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 9, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1596


open D1596
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1596
namespace Bench.D1776
namespace D1776
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 14), (1, 18), (2, 3), (2, 14), (3, 4), (3, 14), (3, 16), (4, 5), (4, 16), (5, 6), (5, 13), (5, 15), (5, 16), (6, 7), (6, 11), (6, 13), (7, 8), (7, 11), (8, 9), (8, 11), (8, 12), (9, 10), (9, 12), (9, 17), (10, 17), (10, 18), (11, 12), (11, 13), (12, 13), (12, 14), (12, 15), (12, 17), (13, 15), (14, 15), (14, 16), (14, 17), (14, 18), (15, 16), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 35, 39], [[33, 35, 39]]⟩,
  ⟨[(1, 2)], 1, [26, 27], [[26, 27, 35]]⟩,
  ⟨[], 1, [25, 28], [[25, 27, 28]]⟩,
  ⟨[(1, 3)], 2, [29, 40], [[39, 40, 42], [28, 29, 42]]⟩,
  ⟨[(3, 4)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[], 2, [0, 4], [[0, 2, 5], [4, 5, 40]]⟩,
  ⟨[(2, 4)], 1, [22, 24], [[22, 24, 26]]⟩,
  ⟨[], 1, [23, 30], [[23, 24, 30]]⟩,
  ⟨[(5, 6)], 1, [20, 21], [[20, 21, 23]]⟩,
  ⟨[(5, 7)], 1, [31, 32], [[30, 31, 32]]⟩,
  ⟨[(5, 8)], 2, [17, 19], [[18, 19, 31], [17, 18, 21]]⟩,
  ⟨[(0, 7), (5, 8)], 2, [36, 37], [[32, 34, 36], [33, 34, 37]]⟩,
  ⟨[(5, 8)], 2, [13, 15], [[14, 15, 36], [13, 14, 19]]⟩,
  ⟨[(5, 7)], 2, [16, 38], [[37, 38, 41], [15, 16, 41]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 38]]⟩,
  ⟨[(7, 8)], 2, [8, 11], [[8, 10, 12], [11, 12, 16]]⟩,
  ⟨[(2, 8), (7, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 3), (1, 8), (2, 9), (3, 9), (4, 7), (6, 9), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[272713, 17967433, 18761, 17, 35145, 1097, 139602249, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [17], [], [0], [], [0, 1], [], [], [2], [], [], [], [2, 3], [], [], [8], [], [12], [], [12, 14], [], [], [16], [], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], [12, 14, 15], [8, 11], [8, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [7, 8, 9, 11, 12, 13, 14, 15], [16, 23], [7], [0, 1, 2, 3, 4, 5, 6], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 23, 24], [17, 18], [2, 3, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1776


open D1776
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1776
namespace Bench.D2628
namespace D2628
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 16), (1, 17), (1, 18), (2, 3), (2, 11), (2, 17), (3, 4), (3, 11), (3, 12), (4, 5), (4, 12), (4, 13), (5, 6), (5, 13), (6, 7), (6, 13), (6, 14), (7, 8), (7, 14), (8, 9), (8, 14), (8, 15), (9, 10), (9, 15), (10, 15), (10, 18), (11, 12), (11, 14), (11, 17), (12, 13), (12, 14), (13, 14), (14, 15), (14, 16), (14, 17), (15, 16), (15, 18), (16, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [39, 40, 42], [[39, 40, 42]]⟩,
  ⟨[], 1, [4, 6], [[4, 6, 42]]⟩,
  ⟨[(0, 3)], 1, [36, 37], [[36, 37, 39]]⟩,
  ⟨[(2, 3)], 2, [5, 38], [[4, 5, 41], [37, 38, 41]]⟩,
  ⟨[(3, 4)], 1, [3, 9], [[3, 5, 9]]⟩,
  ⟨[(3, 4)], 2, [8, 31], [[8, 9, 32], [31, 32, 38]]⟩,
  ⟨[], 1, [30, 34], [[30, 31, 34]]⟩,
  ⟨[(4, 6)], 2, [7, 12], [[11, 12, 30], [7, 8, 11]]⟩,
  ⟨[(0, 6)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [29], [[1, 2, 29]]⟩,
  ⟨[(1, 6)], 2, [28], [[28, 29, 40]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 28]]⟩,
  ⟨[(2, 6)], 2, [23, 24], [[23, 25, 27], [24, 25, 36]]⟩,
  ⟨[(0, 7)], 1, [10, 14], [[10, 12, 14]]⟩,
  ⟨[(4, 7)], 2, [15, 35], [[33, 34, 35], [14, 15, 33]]⟩,
  ⟨[], 1, [19, 20], [[19, 20, 35]]⟩,
  ⟨[(0, 8)], 2, [18, 21], [[21, 22, 24], [18, 20, 22]]⟩,
  ⟨[(0, 8), (7, 9)], 2, [13, 16], [[16, 17, 19], [13, 15, 17]]⟩,
  ⟨[(0, 1), (1, 3), (2, 5), (3, 4), (4, 8), (5, 9), (6, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[265, 4233, 33929, 1123465, 35988617, 17, 33, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [], [13], [], [], [19], [], [15], [], [], [7], [], [], [1], [], [0, 1], [], [], [3], [], [2, 3], [], [], [8], [8, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [14, 15], [0, 1, 4, 5, 6, 7, 14, 15, 16], [17, 19], [6, 7], [0, 1, 4, 5, 6, 7], [0, 1, 4], [2, 3, 9], [0, 1, 4, 5, 6, 7, 14, 15, 16, 17, 18, 19, 20, 21], [0, 1, 4, 5, 6, 7, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 9, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [20], [13, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2628


open D2628
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2628
noncomputable def D0314seed1_0 := weave 16 Bench.D0314.init Bench.D1575.init
noncomputable def D0314seed1_1 := weave 16 Bench.D1577.init Bench.D1578.init
noncomputable def D0314seed1_2 := weave 16 Bench.D1592.init Bench.D1596.init
noncomputable def D0314seed1_3 := weave 16 Bench.D1776.init Bench.D2628.init
noncomputable def D0314seed2_0 := weave 17 D0314seed1_0 D0314seed1_1
noncomputable def D0314seed2_1 := weave 17 D0314seed1_2 D0314seed1_3
noncomputable def D0314seed3_0 := weave 18 D0314seed2_0 D0314seed2_1
theorem D0314v0 : Verified Wide11x3.dims Wide11x3.wires D0314seed3_0 0 D0314seed3_0 := start _ _ _
theorem D0314ck8 : checkChunk Wide11x3.dims Wide11x3.wires (validMask Wide11x3.dims) 8 D0314seed3_0 = true := by decide +kernel
theorem D0314v8 : Verified Wide11x3.dims Wide11x3.wires D0314seed3_0 8 (validMask Wide11x3.dims) := chunk_verified (n:=8) Wide11x3.good Wide11x3.perm D0314v0 D0314ck8
theorem D0314split3_0 : Full Wide11x2.dims Wide11x2.wires D0314seed2_0 8 ∧ Full Wide11x2.dims Wide11x2.wires D0314seed2_1 8 :=
  split_batch (n:=18) Wide11x2.good Wide11x3.good Wide11x3.mapped rfl D0314v8
theorem D0314split2_0 : Full Wide11x1.dims Wide11x1.wires D0314seed1_0 8 ∧ Full Wide11x1.dims Wide11x1.wires D0314seed1_1 8 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0314split3_0.1
theorem D0314split2_1 : Full Wide11x1.dims Wide11x1.wires D0314seed1_2 8 ∧ Full Wide11x1.dims Wide11x1.wires D0314seed1_3 8 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0314split3_0.2
theorem D0314split1_0 : Full gs net Bench.D0314.init 8 ∧ Full gs net Bench.D1575.init 8 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0314split2_0.1
theorem D0314split1_1 : Full gs net Bench.D1577.init 8 ∧ Full gs net Bench.D1578.init 8 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0314split2_0.2
theorem D0314split1_2 : Full gs net Bench.D1592.init 8 ∧ Full gs net Bench.D1596.init 8 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0314split2_1.1
theorem D0314split1_3 : Full gs net Bench.D1776.init 8 ∧ Full gs net Bench.D2628.init 8 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0314split2_1.2
theorem Bench.D0314.result : Certified Bench.D0314.D0314.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0314.program_ok routing D0314split1_0.1
#print axioms Bench.D0314.result
theorem Bench.D1575.result : Certified Bench.D1575.D1575.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1575.program_ok routing D0314split1_0.2
#print axioms Bench.D1575.result
theorem Bench.D1577.result : Certified Bench.D1577.D1577.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1577.program_ok routing D0314split1_1.1
#print axioms Bench.D1577.result
theorem Bench.D1578.result : Certified Bench.D1578.D1578.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1578.program_ok routing D0314split1_1.2
#print axioms Bench.D1578.result
theorem Bench.D1592.result : Certified Bench.D1592.D1592.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1592.program_ok routing D0314split1_2.1
#print axioms Bench.D1592.result
theorem Bench.D1596.result : Certified Bench.D1596.D1596.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1596.program_ok routing D0314split1_2.2
#print axioms Bench.D1596.result
theorem Bench.D1776.result : Certified Bench.D1776.D1776.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1776.program_ok routing D0314split1_3.1
#print axioms Bench.D1776.result
theorem Bench.D2628.result : Certified Bench.D2628.D2628.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2628.program_ok routing D0314split1_3.2
#print axioms Bench.D2628.result
