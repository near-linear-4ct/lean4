import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D1636
namespace D1636
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 13), (1, 16), (1, 19), (2, 3), (2, 16), (3, 4), (3, 16), (3, 17), (4, 5), (4, 17), (5, 6), (5, 14), (5, 17), (6, 7), (6, 12), (6, 14), (7, 8), (7, 12), (8, 9), (8, 12), (8, 18), (9, 10), (9, 15), (9, 18), (10, 11), (10, 15), (11, 15), (11, 19), (12, 14), (12, 16), (12, 18), (13, 15), (13, 16), (13, 18), (13, 19), (14, 16), (14, 17), (15, 18), (15, 19), (16, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 38, 42], [[35, 38, 42]]⟩,
  ⟨[(0, 2)], 1, [37, 41], [[35, 37, 41]]⟩,
  ⟨[(1, 3)], 1, [4, 6], [[4, 6, 38]]⟩,
  ⟨[(2, 4)], 2, [5, 44], [[36, 37, 44], [4, 5, 36]]⟩,
  ⟨[(0, 4)], 1, [30, 31], [[30, 31, 42]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(2, 4)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(1, 4)], 1, [26, 27], [[26, 27, 41]]⟩,
  ⟨[], 1, [22, 24], [[22, 24, 27]]⟩,
  ⟨[(0, 5)], 2, [23, 33], [[23, 24, 34], [33, 34, 44]]⟩,
  ⟨[(2, 5), (4, 6)], 2, [25, 28], [[28, 29, 30], [25, 26, 29]]⟩,
  ⟨[(2, 6)], 1, [20, 21], [[20, 21, 23]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 21]]⟩,
  ⟨[(4, 7)], 2, [19, 39], [[32, 33, 39], [18, 19, 32]]⟩,
  ⟨[], 1, [40, 43], [[39, 40, 43]]⟩,
  ⟨[(7, 9)], 2, [14, 16], [[15, 16, 40], [14, 15, 19]]⟩,
  ⟨[(7, 9)], 1, [10, 11], [[10, 11, 43]]⟩,
  ⟨[(7, 9)], 2, [9, 12], [[9, 11, 13], [12, 13, 16]]⟩,
  ⟨[(3, 9), (7, 10)], 2, [3, 7], [[7, 8, 10], [3, 5, 8]]⟩,
  ⟨[(0, 1), (1, 9), (2, 10), (4, 7), (5, 8), (6, 7), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[283273, 17, 37513, 72503945, 33, 2185, 17977993, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [], [18], [], [1], [], [0, 1], [], [], [2], [], [], [2, 3], [], [], [6], [], [10], [], [10, 11], [], [], [], [16], [], [13], [12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25], [6, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 21, 22, 24], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 21, 22], [18, 23], [0, 1, 2, 3, 4, 5, 7], [2, 3, 5], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1636


open D1636
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1636
namespace Bench.D1637
namespace D1637
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 16), (1, 19), (2, 3), (2, 16), (2, 17), (3, 4), (3, 17), (4, 5), (4, 14), (4, 17), (5, 6), (5, 14), (5, 15), (6, 7), (6, 12), (6, 15), (7, 8), (7, 12), (8, 9), (8, 12), (8, 18), (9, 10), (9, 13), (9, 18), (10, 11), (10, 13), (11, 13), (11, 19), (12, 15), (12, 18), (13, 15), (13, 18), (13, 19), (14, 15), (14, 16), (14, 17), (15, 16), (15, 18), (15, 19), (16, 17), (16, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 36, 42], [[34, 36, 42]]⟩,
  ⟨[(0, 2)], 1, [35, 41], [[34, 35, 41]]⟩,
  ⟨[(0, 3)], 1, [40, 44], [[40, 42, 44]]⟩,
  ⟨[(0, 4)], 1, [32, 33], [[32, 33, 41]]⟩,
  ⟨[(3, 5)], 1, [37, 38], [[37, 38, 40]]⟩,
  ⟨[(5, 6)], 1, [15, 16], [[15, 16, 37]]⟩,
  ⟨[(4, 6)], 2, [14, 18], [[14, 16, 19], [18, 19, 32]]⟩,
  ⟨[(2, 7)], 1, [26, 27], [[26, 27, 35]]⟩,
  ⟨[(3, 7)], 2, [22, 23], [[22, 24, 27], [23, 24, 33]]⟩,
  ⟨[(2, 7)], 2, [17, 20], [[17, 18, 21], [20, 21, 23]]⟩,
  ⟨[(1, 8)], 1, [30, 31], [[30, 31, 36]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(0, 8)], 2, [0, 4], [[4, 5, 44], [0, 2, 5]]⟩,
  ⟨[(0, 8), (3, 9)], 2, [25, 28], [[28, 29, 30], [25, 26, 29]]⟩,
  ⟨[(4, 9)], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(5, 9)], 2, [13, 43], [[12, 13, 39], [38, 39, 43]]⟩,
  ⟨[(3, 9)], 2, [3, 8], [[7, 8, 43], [3, 4, 7]]⟩,
  ⟨[(3, 9)], 2, [6, 9], [[9, 10, 13], [6, 8, 10]]⟩,
  ⟨[(1, 3), (2, 9), (3, 10), (4, 5), (5, 6), (6, 7), (7, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[281161, 72501833, 4681, 68169, 17, 265, 17975881, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [10], [], [3], [], [], [1], [], [], [0, 1], [], [6], [], [], [], [18], [], [13], [], [13, 14], [], [], [], [15], [], [8], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [18, 19], [13, 14, 16], [13, 14, 15, 16, 17, 18, 19, 22, 24], [15, 17], [0, 1, 2, 3, 4, 5, 6, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [6, 20], [0, 1, 2, 3, 4, 5], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 20, 21], [13, 14, 16, 18, 19, 22], [0, 1, 2, 3, 4, 5, 6, 9, 10, 20, 21, 23], [2, 3], [9, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1637


open D1637
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1637
namespace Bench.D1642
namespace D1642
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 15), (1, 19), (2, 3), (2, 15), (2, 16), (3, 4), (3, 16), (4, 5), (4, 16), (4, 17), (5, 6), (5, 14), (5, 17), (6, 7), (6, 14), (6, 18), (7, 8), (7, 18), (8, 9), (8, 12), (8, 18), (9, 10), (9, 12), (9, 13), (10, 11), (10, 13), (11, 13), (11, 19), (12, 13), (12, 14), (12, 15), (12, 18), (13, 15), (13, 19), (14, 15), (14, 17), (14, 18), (15, 16), (15, 17), (15, 19), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 43], [[4, 5, 43]]⟩,
  ⟨[(0, 2)], 2, [30, 36], [[30, 31, 37], [36, 37, 43]]⟩,
  ⟨[(2, 3)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[], 1, [25, 27], [[25, 27, 29]]⟩,
  ⟨[(2, 4)], 2, [26, 34], [[32, 34, 36], [26, 27, 32]]⟩,
  ⟨[(4, 5)], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[], 1, [24, 35], [[23, 24, 35]]⟩,
  ⟨[(4, 6)], 2, [38, 40], [[33, 35, 40], [33, 34, 38]]⟩,
  ⟨[(4, 7)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[(4, 7)], 2, [17, 18], [[17, 19, 21], [18, 19, 40]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 18]]⟩,
  ⟨[(6, 8)], 2, [16, 42], [[15, 16, 39], [38, 39, 42]]⟩,
  ⟨[(8, 9)], 1, [11, 13], [[11, 13, 16]]⟩,
  ⟨[(8, 9)], 2, [12, 41], [[12, 13, 44], [41, 42, 44]]⟩,
  ⟨[(0, 9)], 2, [3, 8], [[3, 4, 7], [7, 8, 41]]⟩,
  ⟨[(0, 9)], 2, [6, 9], [[6, 8, 10], [9, 10, 12]]⟩,
  ⟨[(0, 1), (2, 9), (3, 10), (4, 8), (5, 6), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9587273, 139610697, 35401, 17, 265, 8777, 543305, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [24], [], [2], [], [], [0], [], [0, 1], [], [], [], [6], [], [9], [], [], [10], [], [], [10, 12], [], [16], [], [], [19], [19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [16, 18], [9, 10, 11, 12, 13, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [10, 12, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8], [6, 7], [9, 11], [2, 3], [0, 1, 2, 3, 4, 5], [23, 24], [0, 1, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1642


open D1642
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1642
namespace Bench.D1643
namespace D1643
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 17), (3, 4), (3, 13), (3, 17), (4, 5), (4, 13), (5, 6), (5, 12), (5, 13), (6, 7), (6, 12), (7, 8), (7, 12), (7, 14), (8, 9), (8, 14), (8, 16), (9, 10), (9, 16), (9, 18), (10, 11), (10, 18), (11, 15), (11, 18), (11, 19), (12, 13), (12, 14), (13, 14), (13, 15), (13, 16), (13, 17), (14, 16), (15, 16), (15, 17), (15, 18), (15, 19), (16, 18), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 44], [[4, 5, 44]]⟩,
  ⟨[(0, 2)], 2, [29, 40], [[40, 42, 44], [29, 31, 42]]⟩,
  ⟨[(2, 3)], 1, [30, 41], [[29, 30, 41]]⟩,
  ⟨[], 1, [39, 43], [[39, 41, 43]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 43]]⟩,
  ⟨[(5, 6)], 1, [21, 23], [[21, 23, 25]]⟩,
  ⟨[], 1, [22, 38], [[22, 23, 38]]⟩,
  ⟨[(4, 7)], 2, [34, 35], [[34, 36, 38], [35, 36, 39]]⟩,
  ⟨[(2, 7)], 2, [37], [[35, 37, 40]]⟩,
  ⟨[(3, 6), (5, 7)], 2, [24, 27], [[24, 26, 28], [27, 28, 30]]⟩,
  ⟨[(4, 7)], 1, [18, 20], [[18, 20, 22]]⟩,
  ⟨[(2, 7)], 2, [19, 32], [[32, 33, 34], [19, 20, 33]]⟩,
  ⟨[(0, 8)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(5, 8)], 2, [6, 9], [[6, 7, 10], [9, 10, 37]]⟩,
  ⟨[(7, 9)], 1, [16, 17], [[16, 17, 19]]⟩,
  ⟨[(0, 9)], 2, [13, 15], [[14, 15, 32], [13, 14, 17]]⟩,
  ⟨[(7, 9)], 2, [8, 11], [[8, 9, 12], [11, 12, 15]]⟩,
  ⟨[(0, 1), (1, 5), (2, 8), (3, 9), (4, 10), (5, 7), (6, 7), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 585, 1124681, 690301257, 8726857, 17, 69544265, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [24], [], [7], [], [], [5, 7], [], [0], [], [], [0, 1], [], [3], [], [3, 4], [], [], [10], [], [], [17], [], [], [11], [], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2], [3, 4, 9], [0, 1, 2, 3, 4, 8, 9], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20], [0, 1, 2, 3, 4, 8, 9, 10, 14, 16], [5, 6, 7], [10, 16], [11, 12, 17, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [11, 12, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24], [17, 18], [23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1643


open D1643
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1643
namespace Bench.D1644
namespace D1644
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 14), (1, 16), (1, 19), (2, 3), (2, 16), (3, 4), (3, 16), (3, 18), (4, 5), (4, 18), (5, 6), (5, 13), (5, 18), (6, 7), (6, 13), (7, 8), (7, 12), (7, 13), (8, 9), (8, 12), (8, 15), (9, 10), (9, 15), (9, 17), (10, 11), (10, 17), (11, 17), (11, 19), (12, 13), (12, 15), (12, 18), (13, 18), (14, 15), (14, 16), (14, 17), (14, 18), (14, 19), (15, 17), (15, 18), (16, 18), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [37, 39, 43], [[37, 39, 43]]⟩,
  ⟨[(0, 2)], 1, [4, 5], [[4, 5, 37]]⟩,
  ⟨[(2, 3)], 1, [6, 40], [[4, 6, 40]]⟩,
  ⟨[(1, 4)], 1, [36, 42], [[36, 39, 42]]⟩,
  ⟨[(1, 5)], 2, [41, 44], [[36, 38, 41], [38, 40, 44]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 44]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(3, 5)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(4, 5)], 1, [26, 27], [[26, 27, 41]]⟩,
  ⟨[(3, 5)], 2, [25, 28], [[28, 29, 30], [25, 27, 29]]⟩,
  ⟨[(3, 6)], 1, [22, 24], [[22, 24, 26]]⟩,
  ⟨[(1, 6)], 2, [23, 34], [[23, 24, 33], [33, 34, 42]]⟩,
  ⟨[(6, 7)], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[(6, 7)], 2, [21, 35], [[20, 21, 32], [32, 34, 35]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 35]]⟩,
  ⟨[(7, 9)], 2, [14, 17], [[14, 15, 18], [17, 18, 21]]⟩,
  ⟨[(7, 9)], 1, [12, 13], [[12, 13, 16]]⟩,
  ⟨[(0, 9)], 2, [9, 10], [[10, 11, 43], [9, 11, 13]]⟩,
  ⟨[(2, 9)], 2, [3, 7], [[3, 5, 8], [7, 8, 10]]⟩,
  ⟨[(0, 4), (1, 9), (2, 10), (3, 10), (5, 8), (6, 7), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1200777, 37513, 17, 17453705, 33, 139088521, 2185, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [], [17], [], [0], [], [0, 1], [], [], [3], [], [], [3, 4], [], [5], [], [], [5, 6], [], [10], [], [], [13], [], [], [15], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25], [5, 6, 8], [10, 11], [3, 4, 5, 6, 7, 8, 9], [3, 4, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22, 24, 25], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 20, 22, 24, 25], [0, 1, 2, 24, 25], [17, 23], [13, 16], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1644


open D1644
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1644
namespace Bench.D1645
namespace D1645
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 17), (3, 4), (3, 14), (3, 17), (4, 5), (4, 14), (4, 18), (5, 6), (5, 18), (6, 7), (6, 15), (6, 18), (7, 8), (7, 15), (8, 9), (8, 13), (8, 15), (9, 10), (9, 13), (10, 11), (10, 12), (10, 13), (11, 12), (11, 16), (11, 19), (12, 13), (12, 15), (12, 16), (13, 15), (14, 15), (14, 16), (14, 17), (14, 18), (15, 16), (15, 18), (16, 17), (16, 19), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 44], [[4, 5, 44]]⟩,
  ⟨[(0, 2)], 2, [30, 42], [[42, 43, 44], [30, 31, 43]]⟩,
  ⟨[(2, 3)], 1, [29, 34], [[29, 30, 34]]⟩,
  ⟨[], 1, [33, 40], [[33, 34, 40]]⟩,
  ⟨[(4, 5)], 1, [32, 35], [[32, 33, 35]]⟩,
  ⟨[(3, 6)], 2, [26, 28], [[26, 27, 29], [27, 28, 32]]⟩,
  ⟨[(2, 5), (4, 6)], 2, [36, 38], [[36, 37, 40], [37, 38, 42]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 38]]⟩,
  ⟨[(0, 6)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(0, 7)], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(5, 7)], 2, [13, 41], [[12, 13, 39], [36, 39, 41]]⟩,
  ⟨[(3, 8)], 1, [22, 23], [[22, 23, 35]]⟩,
  ⟨[(4, 9)], 2, [21, 24], [[21, 22, 25], [24, 25, 28]]⟩,
  ⟨[(4, 9)], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[(3, 9)], 2, [16, 18], [[16, 17, 20], [17, 18, 41]]⟩,
  ⟨[(7, 9)], 2, [11, 14], [[11, 13, 15], [14, 15, 18]]⟩,
  ⟨[(0, 1), (1, 6), (2, 6), (3, 5), (4, 9), (5, 10), (6, 7), (7, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[153700681, 4802889, 585, 149833, 1160333641, 17, 8521, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [24], [], [11], [], [], [11, 12], [], [10], [], [], [0], [], [], [0, 1], [], [2], [], [], [2, 4], [], [5], [], [], [5, 6], [16], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [5, 6, 17], [2, 4, 5, 6, 7, 17, 18], [16, 20], [2, 4, 7], [0, 1, 3, 8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 16, 17, 18, 19, 20], [11, 12, 13], [8, 10], [2, 4, 5, 6, 7, 16, 17, 18, 19, 20], [0, 1, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24], [23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1645


open D1645
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1645
namespace Bench.D1786
namespace D1786
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 18), (3, 4), (3, 15), (3, 18), (4, 5), (4, 15), (5, 6), (5, 15), (5, 16), (6, 7), (6, 16), (7, 8), (7, 12), (7, 16), (8, 9), (8, 12), (8, 13), (9, 10), (9, 13), (10, 11), (10, 13), (10, 14), (10, 17), (11, 17), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 18), (13, 14), (14, 17), (14, 18), (15, 16), (15, 18), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 39, 42], [[38, 39, 42]]⟩,
  ⟨[(1, 2)], 1, [33, 36], [[33, 36, 39]]⟩,
  ⟨[(2, 3)], 1, [32, 37], [[32, 33, 37]]⟩,
  ⟨[(0, 3)], 2, [27, 29], [[28, 29, 38], [27, 28, 37]]⟩,
  ⟨[(1, 4)], 1, [43, 44], [[42, 43, 44]]⟩,
  ⟨[(1, 5)], 2, [26, 31], [[26, 29, 30], [30, 31, 43]]⟩,
  ⟨[(2, 5)], 1, [34, 41], [[34, 36, 41]]⟩,
  ⟨[(5, 6)], 1, [35, 40], [[34, 35, 40]]⟩,
  ⟨[(0, 7)], 1, [22, 23], [[22, 23, 32]]⟩,
  ⟨[(6, 8)], 2, [18, 20], [[19, 20, 35], [18, 19, 22]]⟩,
  ⟨[(3, 7), (6, 8)], 2, [21, 24], [[24, 25, 27], [21, 23, 25]]⟩,
  ⟨[(2, 8)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(1, 7)], 2, [0, 4], [[4, 5, 44], [0, 2, 5]]⟩,
  ⟨[(0, 8)], 1, [14, 15], [[14, 15, 40]]⟩,
  ⟨[(6, 8)], 2, [13, 16], [[13, 15, 17], [16, 17, 20]]⟩,
  ⟨[(5, 9)], 1, [9, 10], [[9, 10, 41]]⟩,
  ⟨[(6, 10)], 2, [8, 11], [[8, 9, 12], [11, 12, 14]]⟩,
  ⟨[(0, 9), (6, 10)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(0, 7), (1, 9), (2, 10), (3, 7), (4, 6), (5, 8), (6, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[600393, 8726857, 287648073, 585, 35145, 556083529, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [9], [], [0], [], [], [0, 1], [], [2], [], [2, 3], [], [], [5], [], [], [5, 6], [], [14], [], [], [12], [], [11, 12], [], [], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [14, 15], [11, 12, 14, 15, 22, 23], [2, 3, 5, 6, 7, 13, 16], [5, 6, 13], [0, 1, 2, 3, 4, 5, 6, 7, 13, 16, 17], [11, 12, 22], [21], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24], [2, 3, 7], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25], [8, 9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1786


open D1786
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1786
namespace Bench.D1788
namespace D1788
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 16), (2, 18), (3, 4), (3, 16), (4, 5), (4, 15), (4, 16), (4, 17), (5, 6), (5, 15), (6, 7), (6, 14), (6, 15), (7, 8), (7, 14), (8, 9), (8, 13), (8, 14), (9, 10), (9, 12), (9, 13), (10, 11), (10, 12), (11, 12), (11, 19), (12, 13), (12, 15), (12, 17), (12, 18), (12, 19), (13, 14), (13, 15), (14, 15), (15, 17), (16, 17), (16, 18), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [13, 14, 41], [[13, 14, 41]]⟩,
  ⟨[], 1, [42, 43], [[41, 42, 43]]⟩,
  ⟨[(2, 3)], 1, [7, 8], [[7, 8, 42]]⟩,
  ⟨[(0, 4)], 2, [6, 9], [[9, 10, 13], [6, 7, 10]]⟩,
  ⟨[(0, 4)], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[], 1, [5, 44], [[4, 5, 44]]⟩,
  ⟨[(5, 6)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(5, 6)], 2, [30, 35], [[30, 31, 36], [35, 36, 44]]⟩,
  ⟨[(2, 6)], 2, [34], [[34, 35, 43]]⟩,
  ⟨[(1, 5)], 2, [12, 33], [[33, 34, 40], [12, 14, 40]]⟩,
  ⟨[(2, 6)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 29]]⟩,
  ⟨[(2, 7)], 2, [27, 38], [[26, 27, 32], [32, 33, 38]]⟩,
  ⟨[], 1, [37, 39], [[37, 38, 39]]⟩,
  ⟨[(7, 9)], 2, [22, 24], [[23, 24, 37], [22, 23, 27]]⟩,
  ⟨[(7, 9)], 1, [18, 19], [[18, 19, 39]]⟩,
  ⟨[(7, 10)], 2, [17, 20], [[20, 21, 24], [17, 18, 21]]⟩,
  ⟨[(5, 9), (7, 10)], 2, [11, 15], [[11, 12, 16], [15, 16, 19]]⟩,
  ⟨[(0, 1), (1, 4), (2, 3), (3, 4), (4, 9), (5, 10), (6, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[72518217, 9603657, 297545, 4681, 137, 16969, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [18], [], [], [20], [], [22], [], [], [21, 22], [], [], [0], [], [], [0, 1], [], [3], [], [], [2, 3], [], [], [6], [], [10], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25], [6, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25], [2, 3, 5], [0, 1, 2, 3, 4, 5, 7], [0, 1, 4], [13], [21, 22, 25], [20, 23], [20, 21, 22, 23, 24, 25], [18, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1788


open D1788
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1788
noncomputable def D1636seed1_0 := weave 18 Bench.D1636.init Bench.D1637.init
noncomputable def D1636seed1_1 := weave 18 Bench.D1642.init Bench.D1643.init
noncomputable def D1636seed1_2 := weave 18 Bench.D1644.init Bench.D1645.init
noncomputable def D1636seed1_3 := weave 18 Bench.D1786.init Bench.D1788.init
noncomputable def D1636seed2_0 := weave 19 D1636seed1_0 D1636seed1_1
noncomputable def D1636seed2_1 := weave 19 D1636seed1_2 D1636seed1_3
noncomputable def D1636seed3_0 := weave 20 D1636seed2_0 D1636seed2_1
theorem D1636v0 : Verified Wide12x3.dims Wide12x3.wires D1636seed3_0 0 D1636seed3_0 := start _ _ _
theorem D1636ck11 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 11 D1636seed3_0 = true := by decide +kernel
theorem D1636v11 : Verified Wide12x3.dims Wide12x3.wires D1636seed3_0 11 (validMask Wide12x3.dims) := chunk_verified (n:=11) Wide12x3.good Wide12x3.perm D1636v0 D1636ck11
theorem D1636split3_0 : Full Wide12x2.dims Wide12x2.wires D1636seed2_0 11 ∧ Full Wide12x2.dims Wide12x2.wires D1636seed2_1 11 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D1636v11
theorem D1636split2_0 : Full Wide12x1.dims Wide12x1.wires D1636seed1_0 11 ∧ Full Wide12x1.dims Wide12x1.wires D1636seed1_1 11 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1636split3_0.1
theorem D1636split2_1 : Full Wide12x1.dims Wide12x1.wires D1636seed1_2 11 ∧ Full Wide12x1.dims Wide12x1.wires D1636seed1_3 11 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1636split3_0.2
theorem D1636split1_0 : Full gs net Bench.D1636.init 11 ∧ Full gs net Bench.D1637.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1636split2_0.1
theorem D1636split1_1 : Full gs net Bench.D1642.init 11 ∧ Full gs net Bench.D1643.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1636split2_0.2
theorem D1636split1_2 : Full gs net Bench.D1644.init 11 ∧ Full gs net Bench.D1645.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1636split2_1.1
theorem D1636split1_3 : Full gs net Bench.D1786.init 11 ∧ Full gs net Bench.D1788.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1636split2_1.2
theorem Bench.D1636.result : Certified Bench.D1636.D1636.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1636.program_ok routing D1636split1_0.1
#print axioms Bench.D1636.result
theorem Bench.D1637.result : Certified Bench.D1637.D1637.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1637.program_ok routing D1636split1_0.2
#print axioms Bench.D1637.result
theorem Bench.D1642.result : Certified Bench.D1642.D1642.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1642.program_ok routing D1636split1_1.1
#print axioms Bench.D1642.result
theorem Bench.D1643.result : Certified Bench.D1643.D1643.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1643.program_ok routing D1636split1_1.2
#print axioms Bench.D1643.result
theorem Bench.D1644.result : Certified Bench.D1644.D1644.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1644.program_ok routing D1636split1_2.1
#print axioms Bench.D1644.result
theorem Bench.D1645.result : Certified Bench.D1645.D1645.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1645.program_ok routing D1636split1_2.2
#print axioms Bench.D1645.result
theorem Bench.D1786.result : Certified Bench.D1786.D1786.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1786.program_ok routing D1636split1_3.1
#print axioms Bench.D1786.result
theorem Bench.D1788.result : Certified Bench.D1788.D1788.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1788.program_ok routing D1636split1_3.2
#print axioms Bench.D1788.result
