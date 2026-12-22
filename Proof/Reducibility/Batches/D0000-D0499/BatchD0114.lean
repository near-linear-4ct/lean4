import Wide11x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D0114
namespace D0114
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 12), (1, 13), (1, 18), (2, 3), (2, 13), (3, 4), (3, 13), (3, 14), (4, 5), (4, 14), (4, 17), (5, 6), (5, 17), (6, 7), (6, 16), (6, 17), (7, 8), (7, 11), (7, 16), (8, 9), (8, 11), (9, 10), (9, 11), (9, 15), (10, 15), (10, 18), (11, 15), (11, 16), (12, 13), (12, 14), (12, 16), (12, 17), (12, 18), (13, 14), (14, 17), (15, 16), (15, 18), (16, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [25, 27, 28], [[25, 27, 28]]⟩,
  ⟨[(1, 2)], 1, [26, 30], [[26, 27, 30]]⟩,
  ⟨[(1, 3)], 1, [29, 40], [[28, 29, 40]]⟩,
  ⟨[(1, 3)], 2, [31, 42], [[30, 31, 39], [39, 40, 42]]⟩,
  ⟨[(3, 4)], 1, [21, 22], [[21, 22, 31]]⟩,
  ⟨[(2, 5)], 2, [20, 23], [[23, 24, 26], [20, 21, 24]]⟩,
  ⟨[(2, 5)], 1, [17, 18], [[17, 18, 22]]⟩,
  ⟨[], 1, [19, 41], [[18, 19, 41]]⟩,
  ⟨[(3, 6)], 2, [35, 36], [[34, 36, 42], [34, 35, 41]]⟩,
  ⟨[(1, 7)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(1, 6)], 2, [0, 4], [[4, 6, 36], [0, 2, 6]]⟩,
  ⟨[(1, 7)], 1, [33, 38], [[33, 35, 38]]⟩,
  ⟨[(1, 8)], 2, [5, 37], [[32, 33, 37], [4, 5, 32]]⟩,
  ⟨[(1, 8)], 1, [13, 14], [[13, 14, 38]]⟩,
  ⟨[(3, 8)], 2, [12, 15], [[15, 16, 19], [12, 14, 16]]⟩,
  ⟨[(1, 8), (3, 9)], 2, [9, 10], [[9, 11, 13], [10, 11, 37]]⟩,
  ⟨[(7, 8)], 2, [3, 7], [[7, 8, 10], [3, 5, 8]]⟩,
  ⟨[(0, 6), (1, 8), (2, 9), (3, 7), (4, 8), (5, 7), (6, 7), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2265737, 17, 33, 2185, 143823497, 299657, 17033, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [], [11], [], [1], [], [0, 1], [], [], [2], [], [], [5], [], [], [4, 5], [], [], [16], [], [18], [], [17, 18], [], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [17, 18, 23], [16, 19], [8], [0, 1, 3, 7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15], [0, 1, 2, 3, 6, 7, 8, 9], [10, 11], [0, 1, 3], [2, 6], [16, 17, 18, 19, 20, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23], [4, 5, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0114


open D0114
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0114
namespace Bench.D0116
namespace D0116
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 13), (2, 17), (3, 4), (3, 13), (4, 5), (4, 11), (4, 13), (5, 6), (5, 11), (6, 7), (6, 11), (6, 12), (7, 8), (7, 12), (8, 9), (8, 12), (8, 14), (8, 15), (9, 10), (9, 15), (10, 15), (10, 16), (10, 18), (11, 12), (11, 13), (11, 14), (12, 14), (13, 14), (13, 16), (13, 17), (14, 15), (14, 16), (15, 16), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 4, 8], [[3, 4, 8]]⟩,
  ⟨[(1, 2)], 1, [5, 42], [[4, 5, 42]]⟩,
  ⟨[(1, 3)], 1, [7, 36], [[7, 8, 36]]⟩,
  ⟨[(1, 3)], 2, [35, 41], [[35, 36, 40], [40, 41, 42]]⟩,
  ⟨[(2, 4)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [29], [[1, 2, 29]]⟩,
  ⟨[(2, 4)], 2, [28], [[28, 29, 41]]⟩,
  ⟨[(3, 4)], 1, [34, 38], [[34, 35, 38]]⟩,
  ⟨[(3, 4)], 2, [27, 37], [[27, 28, 39], [37, 38, 39]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 37]]⟩,
  ⟨[(5, 6)], 1, [22, 33], [[22, 23, 33]]⟩,
  ⟨[(3, 6)], 2, [30, 31], [[30, 32, 33], [31, 32, 34]]⟩,
  ⟨[(4, 6), (5, 7)], 2, [21, 25], [[25, 26, 27], [21, 24, 26]]⟩,
  ⟨[(1, 7)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(5, 7)], 2, [9, 12], [[12, 13, 31], [9, 10, 13]]⟩,
  ⟨[], 1, [11, 15], [[11, 12, 15]]⟩,
  ⟨[(4, 8)], 2, [14, 18], [[14, 15, 17], [17, 18, 30]]⟩,
  ⟨[(3, 8)], 2, [16, 19], [[16, 18, 20], [19, 20, 22]]⟩,
  ⟨[(0, 2), (1, 2), (2, 5), (3, 7), (5, 7), (6, 8), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 281161, 137, 8997449, 17386057, 304695881, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [19], [], [], [24], [], [7], [], [], [6, 7], [], [4], [], [2, 4], [], [], [0], [], [0, 1], [], [], [], [9], [8, 9], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24], [2, 3, 4], [5, 6, 7], [0, 1, 2, 3, 4, 10, 12], [0, 1, 12], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [22, 24], [13], [8, 9, 13, 14, 15], [8, 9, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 22, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24], [19, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0116


open D0116
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0116
namespace Bench.D0117
namespace D0117
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 11), (1, 18), (2, 3), (2, 11), (2, 16), (3, 4), (3, 13), (3, 16), (4, 5), (4, 13), (4, 14), (5, 6), (5, 14), (6, 7), (6, 12), (6, 14), (7, 8), (7, 12), (7, 15), (8, 9), (8, 15), (9, 10), (9, 15), (9, 17), (10, 17), (10, 18), (11, 16), (11, 17), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (13, 14), (13, 16), (15, 16), (15, 17), (16, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [26, 27, 40], [[26, 27, 40]]⟩,
  ⟨[], 1, [39, 41], [[39, 40, 41]]⟩,
  ⟨[(1, 3)], 1, [25, 28], [[25, 27, 28]]⟩,
  ⟨[(1, 4)], 1, [30, 31], [[30, 31, 41]]⟩,
  ⟨[(1, 4)], 2, [29, 32], [[31, 32, 42], [28, 29, 42]]⟩,
  ⟨[(1, 5)], 1, [7, 8], [[7, 8, 30]]⟩,
  ⟨[(1, 6)], 2, [3, 5], [[3, 4, 7], [4, 5, 32]]⟩,
  ⟨[(4, 6)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(4, 5)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 5)], 1, [35, 36], [[35, 36, 39]]⟩,
  ⟨[], 1, [33, 38], [[33, 36, 38]]⟩,
  ⟨[(1, 6)], 2, [6, 10], [[6, 8, 11], [10, 11, 38]]⟩,
  ⟨[], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[(1, 7)], 2, [14, 34], [[33, 34, 37], [13, 14, 37]]⟩,
  ⟨[(5, 8)], 1, [21, 22], [[21, 22, 35]]⟩,
  ⟨[(5, 9)], 2, [17, 19], [[17, 18, 21], [18, 19, 34]]⟩,
  ⟨[(7, 8)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(0, 8), (5, 9)], 2, [20, 23], [[23, 24, 26], [20, 22, 24]]⟩,
  ⟨[(0, 2), (1, 4), (2, 6), (3, 4), (4, 6), (6, 7), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 299593, 1097, 16969, 4362825, 265, 143823433, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [14], [], [16], [], [], [], [10], [], [9], [], [], [2], [], [], [2, 3], [], [4], [], [], [1], [], [0, 1], [], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], [16, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 21, 23, 24], [14, 17], [2, 3, 5, 7, 8, 9], [2, 3, 5], [4, 6], [2, 3, 5, 7, 8, 9, 10, 11, 12], [8, 9], [10, 11], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [0, 1, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0117


open D0117
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0117
namespace Bench.D0119
namespace D0119
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 14), (2, 16), (3, 4), (3, 14), (3, 15), (4, 5), (4, 15), (5, 6), (5, 13), (5, 15), (6, 7), (6, 12), (6, 13), (7, 8), (7, 12), (8, 9), (8, 11), (8, 12), (9, 10), (9, 11), (10, 11), (10, 17), (10, 18), (11, 12), (11, 13), (11, 17), (12, 13), (13, 15), (13, 17), (14, 15), (14, 16), (14, 17), (15, 17), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[], 1, [28, 42], [[28, 29, 42]]⟩,
  ⟨[], 1, [40, 41], [[40, 41, 42]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 41], [0, 2, 5]]⟩,
  ⟨[(0, 3)], 1, [37, 38], [[37, 38, 40]]⟩,
  ⟨[], 1, [36, 39], [[36, 38, 39]]⟩,
  ⟨[(4, 5)], 1, [10, 11], [[10, 11, 36]]⟩,
  ⟨[(3, 6)], 2, [6, 8], [[6, 7, 10], [7, 8, 37]]⟩,
  ⟨[(4, 6)], 1, [34, 35], [[34, 35, 39]]⟩,
  ⟨[(6, 7)], 1, [15, 16], [[15, 16, 34]]⟩,
  ⟨[(3, 7)], 2, [9, 12], [[12, 13, 16], [9, 11, 13]]⟩,
  ⟨[(0, 7), (4, 8)], 2, [3], [[3, 4, 8]]⟩,
  ⟨[(6, 7)], 1, [31, 32], [[31, 32, 35]]⟩,
  ⟨[(7, 8)], 1, [30, 33], [[30, 31, 33]]⟩,
  ⟨[(3, 8)], 2, [14, 18], [[14, 15, 19], [18, 19, 33]]⟩,
  ⟨[(1, 8), (7, 9)], 2, [27], [[27, 28, 32]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 27]]⟩,
  ⟨[(3, 8)], 2, [22, 24], [[22, 23, 26], [23, 24, 30]]⟩,
  ⟨[(7, 8)], 2, [17, 20], [[20, 21, 24], [17, 18, 21]]⟩,
  ⟨[(0, 2), (1, 6), (2, 5), (3, 5), (5, 6), (6, 8), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9589321, 283209, 37449, 137, 2121, 17, 307384905, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [21], [], [], [10], [], [15], [], [], [12], [], [], [11, 12], [], [], [6], [], [1], [], [], [0, 1], [], [2], [2, 4], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 3], [0, 1, 3, 6, 7, 8], [2, 4, 5], [6, 7], [11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [15, 17], [10, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0119


open D0119
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0119
namespace Bench.D0120
namespace D0120
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 15), (2, 17), (3, 4), (3, 14), (3, 15), (4, 5), (4, 14), (5, 6), (5, 11), (5, 13), (5, 14), (6, 7), (6, 13), (7, 8), (7, 12), (7, 13), (8, 9), (8, 12), (9, 10), (9, 12), (9, 16), (10, 16), (10, 18), (11, 12), (11, 13), (11, 14), (11, 15), (11, 16), (12, 13), (12, 16), (14, 15), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 4, 8], [[3, 4, 8]]⟩,
  ⟨[], 1, [7, 39], [[7, 8, 39]]⟩,
  ⟨[(1, 3)], 1, [5, 42], [[4, 5, 42]]⟩,
  ⟨[(1, 3)], 2, [38, 41], [[40, 41, 42], [38, 39, 40]]⟩,
  ⟨[], 1, [28, 29], [[28, 29, 41]]⟩,
  ⟨[(4, 5)], 1, [25, 27], [[25, 27, 28]]⟩,
  ⟨[], 1, [26, 36], [[26, 27, 36]]⟩,
  ⟨[(3, 6)], 2, [30, 33], [[30, 34, 36], [33, 34, 38]]⟩,
  ⟨[], 1, [32, 37], [[32, 33, 37]]⟩,
  ⟨[(2, 7)], 2, [6, 10], [[6, 7, 11], [10, 11, 37]]⟩,
  ⟨[(4, 8)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(1, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 7)], 1, [15, 17], [[15, 17, 32]]⟩,
  ⟨[(4, 7)], 2, [9, 12], [[12, 13, 17], [9, 10, 13]]⟩,
  ⟨[(4, 7), (6, 8)], 2, [16, 35], [[15, 16, 31], [30, 31, 35]]⟩,
  ⟨[(7, 8)], 1, [14, 19], [[14, 16, 19]]⟩,
  ⟨[(7, 8)], 2, [18, 21], [[18, 19, 22], [21, 22, 35]]⟩,
  ⟨[(3, 8)], 2, [20, 23], [[20, 21, 24], [23, 24, 26]]⟩,
  ⟨[(0, 2), (1, 2), (3, 4), (4, 6), (5, 7), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37449, 2380361, 70217, 1097, 137, 143938121, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [10], [], [], [24], [], [], [12], [], [8], [], [], [], [7, 8], [], [4], [], [], [2, 4], [], [0], [], [0, 1], [], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [2, 3, 4, 5, 6], [5], [7, 8, 9], [7, 8, 9, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 15, 17], [2, 3, 4], [0, 1, 17], [12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17], [23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 21, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24], [10, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0120


open D0120
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0120
namespace Bench.D0121
namespace D0121
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 12), (1, 18), (2, 3), (2, 12), (2, 14), (3, 4), (3, 14), (3, 15), (4, 5), (4, 15), (4, 17), (5, 6), (5, 17), (6, 7), (6, 11), (6, 17), (7, 8), (7, 11), (8, 9), (8, 11), (8, 13), (8, 16), (9, 10), (9, 16), (10, 16), (10, 18), (11, 13), (11, 17), (12, 14), (12, 16), (12, 18), (13, 14), (13, 15), (13, 16), (13, 17), (14, 15), (14, 16), (15, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 1, [28, 42], [[28, 29, 42]]⟩,
  ⟨[(0, 2)], 2, [4, 33], [[4, 5, 34], [33, 34, 42]]⟩,
  ⟨[], 1, [32, 40], [[32, 33, 40]]⟩,
  ⟨[(2, 4)], 2, [3, 8], [[7, 8, 32], [3, 4, 7]]⟩,
  ⟨[(2, 4)], 1, [35, 37], [[35, 37, 40]]⟩,
  ⟨[(4, 5)], 1, [36, 39], [[35, 36, 39]]⟩,
  ⟨[(2, 5)], 2, [6, 11], [[10, 11, 39], [6, 8, 10]]⟩,
  ⟨[(0, 6)], 1, [26, 27], [[26, 27, 28]]⟩,
  ⟨[(4, 6)], 2, [22, 24], [[22, 25, 27], [24, 25, 37]]⟩,
  ⟨[], 1, [23, 30], [[23, 24, 30]]⟩,
  ⟨[(2, 7)], 2, [31, 41], [[30, 31, 38], [36, 38, 41]]⟩,
  ⟨[(7, 8)], 1, [18, 19], [[18, 19, 31]]⟩,
  ⟨[(2, 9)], 2, [17, 20], [[17, 18, 21], [20, 21, 23]]⟩,
  ⟨[(0, 8), (7, 9)], 2, [9, 14], [[13, 14, 41], [9, 11, 13]]⟩,
  ⟨[(2, 8)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(0, 1), (1, 3), (2, 5), (3, 5), (4, 8), (5, 9), (6, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[299593, 17, 17994313, 265, 2121, 34771529, 16969, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [23], [], [18], [], [], [14], [], [], [3], [], [], [0], [], [], [0, 1], [], [4], [], [4, 5], [], [], [], [10], [10, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [4, 5, 9], [0, 1, 6], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19], [20, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [11], [0, 1, 4, 5, 6, 7, 9], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0121


open D0121
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0121
namespace Bench.D0122
namespace D0122
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 13), (1, 16), (1, 18), (2, 3), (2, 16), (3, 4), (3, 11), (3, 16), (4, 5), (4, 11), (5, 6), (5, 11), (5, 17), (6, 7), (6, 14), (6, 17), (7, 8), (7, 14), (7, 15), (8, 9), (8, 12), (8, 15), (9, 10), (9, 12), (10, 12), (10, 18), (11, 16), (11, 17), (12, 15), (12, 18), (13, 14), (13, 15), (13, 16), (13, 18), (14, 15), (14, 16), (14, 17), (15, 18), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [14, 16, 19], [[14, 16, 19]]⟩,
  ⟨[], 1, [18, 40], [[18, 19, 40]]⟩,
  ⟨[], 1, [39, 42], [[39, 40, 42]]⟩,
  ⟨[(1, 3)], 2, [15, 30], [[15, 16, 31], [30, 31, 42]]⟩,
  ⟨[], 1, [10, 11], [[10, 11, 30]]⟩,
  ⟨[(3, 5)], 2, [9, 12], [[9, 10, 13], [12, 13, 15]]⟩,
  ⟨[(3, 5)], 1, [7, 8], [[7, 8, 11]]⟩,
  ⟨[], 1, [3, 5], [[3, 5, 8]]⟩,
  ⟨[(1, 6)], 2, [4, 34], [[34, 36, 39], [4, 5, 36]]⟩,
  ⟨[], 1, [35, 38], [[34, 35, 38]]⟩,
  ⟨[(2, 7)], 2, [17, 22], [[21, 22, 38], [17, 18, 21]]⟩,
  ⟨[(2, 7), (6, 8)], 2, [6, 41], [[4, 6, 37], [35, 37, 41]]⟩,
  ⟨[(7, 8)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [29], [[1, 2, 29]]⟩,
  ⟨[(7, 8)], 2, [28, 32], [[28, 29, 33], [32, 33, 41]]⟩,
  ⟨[(6, 8)], 2, [20, 24], [[24, 25, 32], [20, 22, 25]]⟩,
  ⟨[(6, 8)], 2, [23, 26], [[26, 27, 28], [23, 24, 27]]⟩,
  ⟨[(0, 7), (2, 5), (3, 4), (5, 7), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1161, 17977993, 17, 283273, 4346505, 33, 70281, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [], [7], [], [15], [], [], [15, 16], [], [17], [], [17, 18], [], [], [], [24], [], [11], [], [], [], [3], [], [1], [0, 1], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [15, 16, 19], [17, 18, 20], [2, 3], [2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [14], [7, 8], [10, 11], [15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [23, 24], [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [15, 16, 17, 18, 19, 20, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0122


open D0122
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0122
namespace Bench.D0123
namespace D0123
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 16), (3, 4), (3, 16), (3, 17), (4, 5), (4, 12), (4, 17), (5, 6), (5, 11), (5, 12), (6, 7), (6, 11), (7, 8), (7, 11), (7, 13), (8, 9), (8, 13), (8, 14), (9, 10), (9, 14), (10, 14), (10, 15), (10, 18), (11, 12), (11, 13), (12, 13), (12, 14), (12, 15), (12, 17), (13, 14), (14, 15), (15, 17), (15, 18), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 35, 38], [[34, 35, 38]]⟩,
  ⟨[(0, 2)], 1, [33, 37], [[33, 34, 37]]⟩,
  ⟨[(0, 3)], 1, [39, 42], [[38, 39, 42]]⟩,
  ⟨[(0, 4)], 2, [27, 29], [[27, 28, 37], [28, 29, 39]]⟩,
  ⟨[(1, 4)], 1, [12, 13], [[12, 13, 35]]⟩,
  ⟨[], 1, [8, 10], [[8, 10, 13]]⟩,
  ⟨[(0, 5)], 2, [9, 41], [[40, 41, 42], [9, 10, 40]]⟩,
  ⟨[(1, 6)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(1, 5)], 2, [0, 4], [[0, 2, 5], [4, 5, 41]]⟩,
  ⟨[(2, 6)], 1, [32, 36], [[32, 33, 36]]⟩,
  ⟨[(6, 7)], 1, [30, 31], [[30, 31, 32]]⟩,
  ⟨[(4, 8)], 2, [11, 15], [[11, 12, 16], [15, 16, 30]]⟩,
  ⟨[(1, 7), (2, 8)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(3, 8)], 1, [25, 26], [[25, 26, 27]]⟩,
  ⟨[(6, 8)], 2, [22, 23], [[22, 24, 26], [23, 24, 36]]⟩,
  ⟨[(4, 8)], 2, [19, 20], [[20, 21, 31], [19, 21, 23]]⟩,
  ⟨[(2, 8)], 2, [14, 17], [[14, 15, 18], [17, 18, 20]]⟩,
  ⟨[(0, 5), (1, 7), (2, 3), (3, 5), (4, 7), (5, 8), (6, 9), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[35145, 4425, 2246985, 17451337, 306858313, 17, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [13], [], [7], [], [7, 8], [], [], [], [18], [], [], [9], [], [0], [], [0, 1], [], [], [3], [], [], [4], [4, 6], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], [9, 10], [0, 1, 2], [0, 1, 2, 9, 10, 11], [0, 1, 2, 3, 5, 9, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 20, 23], [18, 19], [3, 5], [4, 6, 20], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 18, 19, 20, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 24], [7, 8, 17], [13, 14], [7, 8, 13, 14, 16, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0123


open D0123
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0123
noncomputable def D0114seed1_0 := weave 16 Bench.D0114.init Bench.D0116.init
noncomputable def D0114seed1_1 := weave 16 Bench.D0117.init Bench.D0119.init
noncomputable def D0114seed1_2 := weave 16 Bench.D0120.init Bench.D0121.init
noncomputable def D0114seed1_3 := weave 16 Bench.D0122.init Bench.D0123.init
noncomputable def D0114seed2_0 := weave 17 D0114seed1_0 D0114seed1_1
noncomputable def D0114seed2_1 := weave 17 D0114seed1_2 D0114seed1_3
noncomputable def D0114seed3_0 := weave 18 D0114seed2_0 D0114seed2_1
theorem D0114v0 : Verified Wide11x3.dims Wide11x3.wires D0114seed3_0 0 D0114seed3_0 := start _ _ _
theorem D0114ck7 : checkChunk Wide11x3.dims Wide11x3.wires (validMask Wide11x3.dims) 7 D0114seed3_0 = true := by decide +kernel
theorem D0114v7 : Verified Wide11x3.dims Wide11x3.wires D0114seed3_0 7 (validMask Wide11x3.dims) := chunk_verified (n:=7) Wide11x3.good Wide11x3.perm D0114v0 D0114ck7
theorem D0114split3_0 : Full Wide11x2.dims Wide11x2.wires D0114seed2_0 7 ∧ Full Wide11x2.dims Wide11x2.wires D0114seed2_1 7 :=
  split_batch (n:=18) Wide11x2.good Wide11x3.good Wide11x3.mapped rfl D0114v7
theorem D0114split2_0 : Full Wide11x1.dims Wide11x1.wires D0114seed1_0 7 ∧ Full Wide11x1.dims Wide11x1.wires D0114seed1_1 7 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0114split3_0.1
theorem D0114split2_1 : Full Wide11x1.dims Wide11x1.wires D0114seed1_2 7 ∧ Full Wide11x1.dims Wide11x1.wires D0114seed1_3 7 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0114split3_0.2
theorem D0114split1_0 : Full gs net Bench.D0114.init 7 ∧ Full gs net Bench.D0116.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0114split2_0.1
theorem D0114split1_1 : Full gs net Bench.D0117.init 7 ∧ Full gs net Bench.D0119.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0114split2_0.2
theorem D0114split1_2 : Full gs net Bench.D0120.init 7 ∧ Full gs net Bench.D0121.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0114split2_1.1
theorem D0114split1_3 : Full gs net Bench.D0122.init 7 ∧ Full gs net Bench.D0123.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0114split2_1.2
theorem Bench.D0114.result : Certified Bench.D0114.D0114.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0114.program_ok routing D0114split1_0.1
#print axioms Bench.D0114.result
theorem Bench.D0116.result : Certified Bench.D0116.D0116.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0116.program_ok routing D0114split1_0.2
#print axioms Bench.D0116.result
theorem Bench.D0117.result : Certified Bench.D0117.D0117.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0117.program_ok routing D0114split1_1.1
#print axioms Bench.D0117.result
theorem Bench.D0119.result : Certified Bench.D0119.D0119.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0119.program_ok routing D0114split1_1.2
#print axioms Bench.D0119.result
theorem Bench.D0120.result : Certified Bench.D0120.D0120.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0120.program_ok routing D0114split1_2.1
#print axioms Bench.D0120.result
theorem Bench.D0121.result : Certified Bench.D0121.D0121.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0121.program_ok routing D0114split1_2.2
#print axioms Bench.D0121.result
theorem Bench.D0122.result : Certified Bench.D0122.D0122.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0122.program_ok routing D0114split1_3.1
#print axioms Bench.D0122.result
theorem Bench.D0123.result : Certified Bench.D0123.D0123.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0123.program_ok routing D0114split1_3.2
#print axioms Bench.D0123.result
