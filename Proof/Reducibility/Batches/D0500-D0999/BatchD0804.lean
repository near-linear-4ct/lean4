import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0804
namespace D0804
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 16), (1, 2), (1, 16), (1, 17), (2, 3), (2, 14), (2, 17), (3, 4), (3, 14), (4, 5), (4, 12), (4, 14), (5, 6), (5, 12), (6, 7), (6, 12), (6, 15), (7, 8), (7, 15), (7, 18), (8, 9), (8, 18), (8, 19), (9, 10), (9, 13), (9, 19), (10, 11), (10, 13), (11, 13), (11, 16), (12, 14), (12, 15), (13, 16), (13, 19), (14, 15), (14, 17), (14, 18), (15, 18), (16, 17), (16, 18), (16, 19), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[], 1, [5, 40], [[4, 5, 40]]⟩,
  ⟨[], 1, [41, 43], [[40, 41, 43]]⟩,
  ⟨[(0, 4)], 1, [30, 34], [[30, 31, 34]]⟩,
  ⟨[(3, 4)], 2, [35, 44], [[34, 35, 42], [41, 42, 44]]⟩,
  ⟨[(3, 5)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[(4, 5)], 2, [25, 27], [[26, 27, 35], [25, 26, 29]]⟩,
  ⟨[(3, 5)], 2, [22, 23], [[22, 24, 27], [23, 24, 44]]⟩,
  ⟨[(0, 6)], 1, [37, 38], [[37, 38, 43]]⟩,
  ⟨[(2, 7)], 2, [3, 7], [[7, 8, 37], [3, 5, 8]]⟩,
  ⟨[(0, 7)], 1, [19, 21], [[19, 21, 23]]⟩,
  ⟨[(2, 7)], 2, [20, 36], [[20, 21, 39], [36, 38, 39]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 36]]⟩,
  ⟨[(7, 8)], 2, [16, 17], [[17, 18, 33], [16, 18, 20]]⟩,
  ⟨[(7, 9)], 1, [12, 13], [[12, 13, 32]]⟩,
  ⟨[(7, 10)], 2, [11, 14], [[11, 12, 15], [14, 15, 17]]⟩,
  ⟨[(0, 9), (7, 10)], 2, [6, 9], [[6, 7, 10], [9, 10, 13]]⟩,
  ⟨[(0, 1), (1, 6), (2, 9), (3, 10), (4, 6), (5, 7), (6, 8), (7, 9), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 71912009, 137, 281161, 4, 33, 2181705, 17386057],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [24], [], [], [], [12], [], [0], [], [], [0, 1], [], [2], [], [2, 3], [], [], [6], [], [], [10], [], [], [], [14], [], [17], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 4], [2, 3, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 22, 23, 24], [14, 16], [0, 1, 2, 3, 4, 5, 7], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [6, 8], [23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 20, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13], [10, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0804


open D0804
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0804
namespace Bench.D1605
namespace D1605
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 16), (2, 18), (3, 4), (3, 16), (4, 5), (4, 13), (4, 16), (4, 17), (5, 6), (5, 17), (6, 7), (6, 15), (6, 17), (7, 8), (7, 12), (7, 15), (8, 9), (8, 12), (9, 10), (9, 12), (9, 14), (10, 11), (10, 14), (11, 13), (11, 14), (11, 19), (12, 14), (12, 15), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (13, 19), (14, 15), (15, 17), (16, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [37, 39, 43], [[37, 39, 43]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 43]]⟩,
  ⟨[(1, 3)], 1, [40, 44], [[39, 40, 44]]⟩,
  ⟨[(1, 3)], 2, [3, 5], [[4, 5, 44], [3, 4, 8]]⟩,
  ⟨[(2, 4)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(0, 4)], 2, [9, 12], [[9, 10, 13], [12, 13, 37]]⟩,
  ⟨[(2, 5)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(1, 5)], 2, [30], [[30, 32, 40]]⟩,
  ⟨[], 1, [31, 35], [[30, 31, 35]]⟩,
  ⟨[], 1, [36, 41], [[35, 36, 41]]⟩,
  ⟨[(2, 7)], 2, [14, 42], [[12, 14, 38], [36, 38, 42]]⟩,
  ⟨[(6, 7)], 1, [11, 16], [[11, 14, 16]]⟩,
  ⟨[(6, 7)], 2, [15, 18], [[15, 16, 19], [18, 19, 42]]⟩,
  ⟨[(2, 8)], 1, [33, 34], [[33, 34, 41]]⟩,
  ⟨[(2, 8)], 2, [17, 21], [[17, 18, 22], [21, 22, 34]]⟩,
  ⟨[(2, 9)], 1, [26, 27], [[26, 27, 33]]⟩,
  ⟨[(2, 10)], 2, [20, 23], [[20, 21, 24], [23, 24, 26]]⟩,
  ⟨[(2, 9), (5, 10)], 2, [25, 28], [[25, 27, 29], [28, 29, 31]]⟩,
  ⟨[(0, 1), (1, 3), (2, 3), (3, 4), (4, 6), (5, 7), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2263625, 4681, 143821385, 297545, 137, 16969, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [17], [], [], [22], [], [20], [], [], [18, 20], [], [], [10], [], [], [8, 10], [], [], [5], [], [2], [], [2, 3], [], [], [0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25], [2, 3, 4], [5, 6], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [8, 9, 10, 11, 12], [18, 19, 20], [11], [18, 19, 20, 22, 24, 25], [17, 18, 19, 20, 21, 22, 23, 24, 25], [2, 3, 4, 5, 6, 7], [8, 9, 10], [22, 24], [17, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1605


open D1605
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1605
namespace Bench.D1634
namespace D1634
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 14), (1, 19), (2, 3), (2, 14), (3, 4), (3, 14), (3, 18), (4, 5), (4, 18), (5, 6), (5, 12), (5, 18), (6, 7), (6, 12), (7, 8), (7, 12), (7, 13), (7, 17), (8, 9), (8, 13), (9, 10), (9, 13), (9, 15), (9, 16), (10, 11), (10, 15), (11, 15), (11, 19), (12, 17), (12, 18), (13, 14), (13, 16), (13, 17), (14, 16), (14, 17), (14, 18), (14, 19), (15, 16), (15, 19), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [41, 42, 43], [[41, 42, 43]]⟩,
  ⟨[(0, 2)], 1, [26, 27], [[26, 27, 41]]⟩,
  ⟨[], 1, [25, 35], [[25, 27, 35]]⟩,
  ⟨[(0, 3)], 2, [34, 40], [[37, 40, 43], [34, 35, 37]]⟩,
  ⟨[(1, 4)], 1, [30, 31], [[30, 31, 42]]⟩,
  ⟨[(2, 5)], 2, [24, 28], [[28, 29, 30], [24, 26, 29]]⟩,
  ⟨[(2, 5)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(1, 4)], 2, [0, 4], [[0, 2, 5], [4, 5, 40]]⟩,
  ⟨[(3, 5)], 1, [36, 38], [[34, 36, 38]]⟩,
  ⟨[], 1, [39, 44], [[38, 39, 44]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 44]]⟩,
  ⟨[(5, 8)], 2, [19, 20], [[19, 21, 32], [20, 21, 36]]⟩,
  ⟨[(0, 7)], 2, [18, 22], [[22, 23, 25], [18, 20, 23]]⟩,
  ⟨[(5, 8)], 1, [14, 15], [[14, 15, 33]]⟩,
  ⟨[(0, 9)], 2, [13, 16], [[16, 17, 19], [13, 14, 17]]⟩,
  ⟨[(0, 9)], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(6, 9)], 2, [8, 9], [[8, 10, 12], [9, 10, 39]]⟩,
  ⟨[(3, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 4), (1, 9), (2, 10), (4, 6), (5, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 1124681, 17, 71641417, 138750281, 2173257, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [15], [], [0], [], [0, 1], [], [], [2], [], [], [2, 4], [], [6], [], [5, 6], [], [], [], [9], [], [8, 9], [], [], [], [19], [18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25], [5, 6, 10], [2, 4, 7], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14], [8, 9, 23], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13], [0, 1, 3], [15, 16], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 21, 22, 23], [2, 4, 5, 6, 7, 10, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1634


open D1634
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1634
namespace Bench.D1647
namespace D1647
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 16), (2, 18), (3, 4), (3, 16), (4, 5), (4, 15), (4, 16), (4, 17), (5, 6), (5, 17), (6, 7), (6, 13), (6, 17), (7, 8), (7, 13), (8, 9), (8, 12), (8, 13), (9, 10), (9, 12), (9, 14), (10, 11), (10, 14), (11, 14), (11, 19), (12, 13), (12, 14), (12, 15), (13, 15), (13, 17), (14, 15), (14, 16), (14, 18), (14, 19), (15, 16), (15, 17), (16, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 39, 43], [[38, 39, 43]]⟩,
  ⟨[(1, 2)], 1, [40, 44], [[39, 40, 44]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 44]]⟩,
  ⟨[(1, 4)], 2, [3, 7], [[7, 8, 43], [3, 4, 8]]⟩,
  ⟨[(0, 4)], 1, [37, 41], [[37, 38, 41]]⟩,
  ⟨[(4, 5)], 1, [33, 34], [[33, 34, 37]]⟩,
  ⟨[(4, 6)], 1, [12, 13], [[12, 13, 41]]⟩,
  ⟨[(4, 7)], 1, [32, 35], [[32, 34, 35]]⟩,
  ⟨[(6, 7)], 2, [14, 36], [[35, 36, 42], [12, 14, 42]]⟩,
  ⟨[(6, 8)], 1, [23, 24], [[23, 24, 32]]⟩,
  ⟨[(5, 9)], 2, [22, 27], [[22, 23, 26], [26, 27, 33]]⟩,
  ⟨[(1, 9)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(2, 9)], 2, [30], [[30, 31, 40]]⟩,
  ⟨[(1, 8)], 2, [25, 28], [[25, 27, 29], [28, 29, 30]]⟩,
  ⟨[(0, 8), (4, 9)], 2, [6, 9], [[9, 10, 13], [6, 7, 10]]⟩,
  ⟨[(5, 9)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[(6, 9)], 2, [17, 19], [[17, 18, 21], [18, 19, 36]]⟩,
  ⟨[(7, 9)], 2, [11, 15], [[11, 14, 16], [15, 16, 19]]⟩,
  ⟨[(0, 2), (1, 3), (2, 8), (3, 5), (4, 9), (5, 10), (6, 7), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9603657, 297545, 139627081, 4681, 137, 16969, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [11], [], [], [22], [], [6], [], [], [5, 6], [], [], [0], [], [], [0, 1], [], [2], [], [], [2, 4], [], [12], [], [], [7], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [2, 4, 14], [12, 13], [0, 1, 2, 3, 4, 14, 15, 16, 17], [0, 1, 3, 15, 16], [0, 1, 3], [0, 1, 2, 3, 4, 12, 13, 14, 15, 16, 17, 19], [0, 1, 2, 3, 4, 5, 6, 12, 13, 14, 15, 16, 17, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25], [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [5, 6, 18], [16], [21, 22], [11, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1647


open D1647
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1647
namespace Bench.D1787
namespace D1787
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 16), (1, 19), (2, 3), (2, 15), (2, 16), (3, 4), (3, 15), (4, 5), (4, 13), (4, 15), (5, 6), (5, 13), (6, 7), (6, 13), (6, 17), (7, 8), (7, 17), (8, 9), (8, 12), (8, 17), (8, 18), (9, 10), (9, 12), (9, 14), (10, 11), (10, 14), (11, 14), (11, 19), (12, 14), (12, 15), (12, 18), (13, 15), (13, 17), (13, 18), (14, 15), (14, 16), (14, 19), (15, 16), (15, 18), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 43], [[4, 5, 43]]⟩,
  ⟨[(0, 2)], 2, [30, 39], [[30, 31, 40], [39, 40, 43]]⟩,
  ⟨[], 1, [38, 41], [[38, 39, 41]]⟩,
  ⟨[(3, 4)], 1, [32, 33], [[32, 33, 38]]⟩,
  ⟨[(4, 5)], 1, [26, 27], [[26, 27, 32]]⟩,
  ⟨[(2, 5)], 2, [25, 28], [[25, 27, 29], [28, 29, 30]]⟩,
  ⟨[(2, 6)], 1, [21, 22], [[21, 22, 26]]⟩,
  ⟨[(4, 6)], 2, [24, 42], [[33, 34, 42], [22, 24, 34]]⟩,
  ⟨[(6, 7)], 1, [23, 44], [[23, 24, 44]]⟩,
  ⟨[(6, 7)], 2, [35, 36], [[35, 37, 42], [36, 37, 44]]⟩,
  ⟨[(6, 8)], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[(6, 8)], 2, [16, 17], [[17, 18, 36], [16, 18, 20]]⟩,
  ⟨[(0, 8), (3, 9)], 2, [3, 7], [[7, 8, 41], [3, 4, 8]]⟩,
  ⟨[(7, 9)], 1, [12, 13], [[12, 13, 35]]⟩,
  ⟨[(3, 10)], 2, [11, 14], [[11, 12, 15], [14, 15, 17]]⟩,
  ⟨[(3, 9), (7, 10)], 2, [6, 9], [[9, 10, 13], [6, 7, 10]]⟩,
  ⟨[(0, 1), (1, 8), (2, 9), (3, 10), (4, 10), (5, 7), (6, 8), (7, 8), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4803145, 4681, 136923721, 137, 17, 281161, 17386057, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [24], [], [], [6], [], [1], [], [], [0, 1], [], [2], [], [2, 3], [], [], [8], [], [], [8, 9], [], [], [15], [], [], [16], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [15, 18], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14], [14], [0, 1, 4], [2, 3, 7], [2, 3, 7, 8, 9, 11, 12], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 22, 23, 24], [5, 6], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12], [23, 24], [8, 9, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1787


open D1787
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1787
namespace Bench.D1789
namespace D1789
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 14), (1, 16), (1, 19), (2, 3), (2, 16), (3, 4), (3, 16), (3, 18), (4, 5), (4, 18), (5, 6), (5, 17), (5, 18), (6, 7), (6, 13), (6, 17), (7, 8), (7, 12), (7, 13), (8, 9), (8, 12), (9, 10), (9, 12), (9, 15), (10, 11), (10, 15), (11, 15), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (13, 16), (13, 17), (14, 15), (14, 16), (14, 19), (15, 19), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 38], [[33, 34, 38]]⟩,
  ⟨[], 1, [40, 41], [[38, 40, 41]]⟩,
  ⟨[(0, 3)], 1, [35, 39], [[33, 35, 39]]⟩,
  ⟨[(2, 3)], 2, [5, 6], [[4, 6, 40], [4, 5, 39]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(0, 4)], 2, [30], [[30, 31, 41]]⟩,
  ⟨[(2, 4)], 1, [32, 36], [[32, 35, 36]]⟩,
  ⟨[], 1, [37, 42], [[36, 37, 42]]⟩,
  ⟨[], 1, [43, 44], [[42, 43, 44]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 44]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 16]]⟩,
  ⟨[(6, 8)], 2, [9, 10], [[9, 11, 13], [10, 11, 43]]⟩,
  ⟨[(5, 8), (7, 9)], 2, [14, 18], [[18, 19, 37], [14, 15, 19]]⟩,
  ⟨[(4, 8)], 2, [17, 21], [[21, 22, 32], [17, 18, 22]]⟩,
  ⟨[(3, 8), (7, 9)], 2, [3, 7], [[7, 8, 10], [3, 5, 8]]⟩,
  ⟨[(1, 9)], 1, [26, 27], [[26, 27, 34]]⟩,
  ⟨[(7, 10)], 2, [20, 23], [[23, 24, 26], [20, 21, 24]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [25, 28], [[28, 29, 30], [25, 27, 29]]⟩,
  ⟨[(1, 8), (2, 8), (3, 5), (4, 6), (5, 6), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2249353, 283273, 17, 143807113, 33, 37513, 2185, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [], [20], [], [6], [], [5, 6], [], [], [11], [], [], [11, 13], [], [], [10], [], [], [8], [], [3], [], [2, 3], [], [], [1], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25], [7, 8], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23], [2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [5, 6, 9, 10, 11, 12, 13, 14, 15, 16], [9, 10], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 25], [22], [20, 21], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25], [5, 6, 11, 12, 13, 14, 15], [5, 6, 12], [11, 13, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1789


open D1789
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1789
namespace Bench.D1793
namespace D1793
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 16), (1, 19), (2, 3), (2, 16), (2, 17), (3, 4), (3, 17), (4, 5), (4, 17), (4, 18), (5, 6), (5, 15), (5, 18), (6, 7), (6, 12), (6, 15), (7, 8), (7, 12), (7, 14), (8, 9), (8, 14), (9, 10), (9, 13), (9, 14), (10, 11), (10, 13), (11, 13), (11, 19), (12, 13), (12, 14), (12, 15), (13, 14), (13, 15), (13, 16), (13, 19), (15, 16), (15, 18), (16, 17), (16, 18), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 1, [30, 38], [[30, 31, 38]]⟩,
  ⟨[(0, 2)], 2, [4, 37], [[37, 38, 43], [4, 5, 43]]⟩,
  ⟨[(2, 3)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[], 1, [8, 41], [[7, 8, 41]]⟩,
  ⟨[], 1, [42, 44], [[41, 42, 44]]⟩,
  ⟨[(2, 6)], 2, [36, 40], [[36, 37, 39], [39, 40, 42]]⟩,
  ⟨[(5, 6)], 1, [32, 34], [[32, 34, 36]]⟩,
  ⟨[(5, 7)], 1, [15, 16], [[15, 16, 40]]⟩,
  ⟨[(5, 8)], 2, [14, 18], [[14, 15, 19], [18, 19, 34]]⟩,
  ⟨[(2, 7), (5, 8)], 2, [11, 12], [[12, 13, 44], [11, 13, 16]]⟩,
  ⟨[(4, 7)], 2, [6, 9], [[6, 8, 10], [9, 10, 12]]⟩,
  ⟨[(5, 8)], 1, [17, 21], [[17, 18, 21]]⟩,
  ⟨[(6, 8)], 2, [22, 35], [[21, 22, 33], [32, 33, 35]]⟩,
  ⟨[(8, 9)], 1, [20, 24], [[20, 22, 24]]⟩,
  ⟨[(8, 9)], 2, [23, 26], [[23, 24, 27], [26, 27, 35]]⟩,
  ⟨[(0, 9)], 2, [25, 28], [[25, 26, 29], [28, 29, 30]]⟩,
  ⟨[(0, 1), (1, 3), (2, 7), (3, 5), (5, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[281161, 76696137, 4344393, 35401, 17, 265, 8777, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [24], [], [20], [], [], [8], [], [8, 9], [], [], [], [11], [], [], [12], [], [7], [], [], [4], [], [], [2, 4], [], [0], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [2, 3, 4, 5, 6, 7], [5, 7], [12, 13], [2, 3, 4], [2, 3, 4, 5, 6, 7, 12, 13, 15], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24], [8, 9, 10, 11, 14, 17, 18, 19, 20], [11, 14], [19, 20], [8, 9, 10, 18, 19, 20], [22, 24], [8, 9, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1793


open D1793
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1793
namespace Bench.D1795
namespace D1795
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 14), (1, 19), (2, 3), (2, 13), (2, 14), (3, 4), (3, 13), (3, 18), (4, 5), (4, 15), (4, 18), (5, 6), (5, 15), (6, 7), (6, 15), (6, 16), (7, 8), (7, 16), (7, 17), (8, 9), (8, 17), (9, 10), (9, 12), (9, 17), (10, 11), (10, 12), (11, 12), (11, 19), (12, 13), (12, 14), (12, 17), (12, 18), (12, 19), (13, 14), (13, 18), (14, 19), (15, 16), (15, 18), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 4, 8], [[3, 4, 8]]⟩,
  ⟨[(1, 2)], 1, [5, 39], [[4, 5, 39]]⟩,
  ⟨[(1, 3)], 1, [7, 37], [[7, 8, 37]]⟩,
  ⟨[(1, 3)], 2, [32, 36], [[33, 36, 39], [32, 33, 37]]⟩,
  ⟨[(3, 4)], 1, [35, 38], [[32, 35, 38]]⟩,
  ⟨[(1, 4)], 2, [6, 11], [[10, 11, 38], [6, 7, 10]]⟩,
  ⟨[(3, 5)], 1, [30, 31], [[30, 31, 36]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(2, 5)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(1, 5)], 1, [34, 44], [[34, 35, 44]]⟩,
  ⟨[], 1, [42, 43], [[42, 43, 44]]⟩,
  ⟨[], 1, [40, 41], [[40, 41, 43]]⟩,
  ⟨[(3, 7)], 2, [9, 13], [[13, 14, 41], [9, 11, 14]]⟩,
  ⟨[(2, 8)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[(5, 8)], 2, [25, 27], [[25, 26, 29], [26, 27, 34]]⟩,
  ⟨[(6, 9)], 1, [21, 22], [[21, 22, 42]]⟩,
  ⟨[(3, 10)], 2, [17, 18], [[18, 19, 40], [17, 19, 21]]⟩,
  ⟨[(3, 9), (6, 10)], 2, [20, 23], [[20, 22, 24], [23, 24, 27]]⟩,
  ⟨[(2, 9), (6, 10)], 2, [12, 15], [[15, 16, 18], [12, 13, 16]]⟩,
  ⟨[(0, 1), (2, 4), (3, 7), (4, 9), (5, 10), (6, 7), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[76714569, 137, 17, 8777, 561737, 4362825, 2121, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [15], [], [], [25], [], [19], [], [], [], [11], [], [1], [], [0, 1], [], [], [5], [], [], [2], [], [], [2, 3], [], [7], [7, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 18, 19, 20, 22, 23, 25], [2, 3, 8], [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25], [23, 25], [18, 19], [15, 24], [0, 1, 4], [10, 11], [5, 6], [0, 1, 4, 10, 11, 12], [0, 1, 4, 5, 6, 10, 11, 12, 13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1795


open D1795
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1795
noncomputable def D0804seed1_0 := weave 18 Bench.D0804.init Bench.D1605.init
noncomputable def D0804seed1_1 := weave 18 Bench.D1634.init Bench.D1647.init
noncomputable def D0804seed1_2 := weave 18 Bench.D1787.init Bench.D1789.init
noncomputable def D0804seed1_3 := weave 18 Bench.D1793.init Bench.D1795.init
noncomputable def D0804seed2_0 := weave 19 D0804seed1_0 D0804seed1_1
noncomputable def D0804seed2_1 := weave 19 D0804seed1_2 D0804seed1_3
noncomputable def D0804seed3_0 := weave 20 D0804seed2_0 D0804seed2_1
theorem D0804v0 : Verified Wide12x3.dims Wide12x3.wires D0804seed3_0 0 D0804seed3_0 := start _ _ _
theorem D0804ck12 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 12 D0804seed3_0 = true := by decide +kernel
theorem D0804v12 : Verified Wide12x3.dims Wide12x3.wires D0804seed3_0 12 (validMask Wide12x3.dims) := chunk_verified (n:=12) Wide12x3.good Wide12x3.perm D0804v0 D0804ck12
theorem D0804split3_0 : Full Wide12x2.dims Wide12x2.wires D0804seed2_0 12 ∧ Full Wide12x2.dims Wide12x2.wires D0804seed2_1 12 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0804v12
theorem D0804split2_0 : Full Wide12x1.dims Wide12x1.wires D0804seed1_0 12 ∧ Full Wide12x1.dims Wide12x1.wires D0804seed1_1 12 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0804split3_0.1
theorem D0804split2_1 : Full Wide12x1.dims Wide12x1.wires D0804seed1_2 12 ∧ Full Wide12x1.dims Wide12x1.wires D0804seed1_3 12 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0804split3_0.2
theorem D0804split1_0 : Full gs net Bench.D0804.init 12 ∧ Full gs net Bench.D1605.init 12 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0804split2_0.1
theorem D0804split1_1 : Full gs net Bench.D1634.init 12 ∧ Full gs net Bench.D1647.init 12 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0804split2_0.2
theorem D0804split1_2 : Full gs net Bench.D1787.init 12 ∧ Full gs net Bench.D1789.init 12 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0804split2_1.1
theorem D0804split1_3 : Full gs net Bench.D1793.init 12 ∧ Full gs net Bench.D1795.init 12 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0804split2_1.2
theorem Bench.D0804.result : Certified Bench.D0804.D0804.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0804.program_ok routing D0804split1_0.1
#print axioms Bench.D0804.result
theorem Bench.D1605.result : Certified Bench.D1605.D1605.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1605.program_ok routing D0804split1_0.2
#print axioms Bench.D1605.result
theorem Bench.D1634.result : Certified Bench.D1634.D1634.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1634.program_ok routing D0804split1_1.1
#print axioms Bench.D1634.result
theorem Bench.D1647.result : Certified Bench.D1647.D1647.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1647.program_ok routing D0804split1_1.2
#print axioms Bench.D1647.result
theorem Bench.D1787.result : Certified Bench.D1787.D1787.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1787.program_ok routing D0804split1_2.1
#print axioms Bench.D1787.result
theorem Bench.D1789.result : Certified Bench.D1789.D1789.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1789.program_ok routing D0804split1_2.2
#print axioms Bench.D1789.result
theorem Bench.D1793.result : Certified Bench.D1793.D1793.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1793.program_ok routing D0804split1_3.1
#print axioms Bench.D1793.result
theorem Bench.D1795.result : Certified Bench.D1795.D1795.patch 12 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1795.program_ok routing D0804split1_3.2
#print axioms Bench.D1795.result
