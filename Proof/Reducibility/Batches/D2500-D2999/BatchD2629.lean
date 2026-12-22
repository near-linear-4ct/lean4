import Wide11x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D2629
namespace D2629
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 11), (2, 17), (3, 4), (3, 11), (4, 5), (4, 11), (4, 12), (5, 6), (5, 12), (6, 7), (6, 12), (6, 14), (7, 8), (7, 13), (7, 14), (8, 9), (8, 13), (8, 16), (9, 10), (9, 15), (9, 16), (10, 15), (10, 18), (11, 12), (11, 13), (11, 14), (11, 15), (11, 16), (11, 17), (12, 14), (13, 14), (13, 16), (15, 16), (15, 17), (15, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 39], [[33, 34, 39]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 39]]⟩,
  ⟨[(2, 3)], 1, [25, 28], [[25, 26, 28]]⟩,
  ⟨[(0, 4)], 1, [35, 40], [[33, 35, 40]]⟩,
  ⟨[(0, 4)], 2, [29, 42], [[40, 41, 42], [28, 29, 41]]⟩,
  ⟨[(1, 5)], 1, [31, 38], [[31, 34, 38]]⟩,
  ⟨[(2, 5)], 2, [22, 23], [[22, 24, 27], [23, 24, 38]]⟩,
  ⟨[], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[(2, 6)], 2, [21, 32], [[31, 32, 37], [20, 21, 37]]⟩,
  ⟨[(1, 7)], 1, [4, 5], [[4, 5, 42]]⟩,
  ⟨[(0, 8)], 2, [3, 7], [[7, 8, 35], [3, 4, 8]]⟩,
  ⟨[(4, 8)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(0, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(6, 7)], 1, [16, 18], [[16, 18, 21]]⟩,
  ⟨[(1, 7)], 2, [17, 30], [[17, 18, 36], [30, 32, 36]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 30]]⟩,
  ⟨[(7, 8)], 2, [11, 14], [[11, 13, 15], [14, 15, 17]]⟩,
  ⟨[(4, 8), (7, 9)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(0, 6), (1, 6), (2, 8), (3, 9), (5, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 8777, 1133129, 281161, 71912009, 17386057, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [8], [], [], [11], [], [1], [], [0, 1], [], [], [2], [], [2, 3], [], [], [], [7], [], [15], [], [], [], [16], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14], [0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15, 16, 17, 18, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15, 17, 18], [10, 11], [2, 3, 5], [7, 14], [15, 17], [16, 23], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 14, 15, 16, 17, 18, 21, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24], [8, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2629


open D2629
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2629
namespace Bench.D2837
namespace D2837
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 14), (1, 18), (2, 3), (2, 14), (3, 4), (3, 11), (3, 14), (4, 5), (4, 11), (4, 12), (4, 13), (5, 6), (5, 13), (5, 17), (6, 7), (6, 17), (7, 8), (7, 16), (7, 17), (8, 9), (8, 12), (8, 16), (8, 19), (9, 10), (9, 19), (10, 15), (10, 18), (10, 19), (11, 12), (11, 14), (11, 15), (11, 18), (12, 13), (12, 15), (12, 16), (12, 19), (13, 16), (13, 17), (14, 18), (15, 18), (15, 19), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [32, 34, 37], [[32, 34, 37]]⟩,
  ⟨[(1, 2)], 1, [35, 43], [[34, 35, 43]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 43]]⟩,
  ⟨[(1, 4)], 2, [31, 39], [[37, 39, 44], [29, 31, 44]]⟩,
  ⟨[(2, 4)], 1, [33, 42], [[33, 35, 42]]⟩,
  ⟨[(4, 5)], 1, [9, 10], [[9, 10, 33]]⟩,
  ⟨[(0, 6)], 2, [8, 13], [[8, 9, 12], [12, 13, 32]]⟩,
  ⟨[(1, 6)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(4, 5)], 2, [0, 4], [[4, 5, 42], [0, 2, 5]]⟩,
  ⟨[(1, 6)], 1, [14, 36], [[13, 14, 36]]⟩,
  ⟨[], 1, [38, 40], [[36, 38, 40]]⟩,
  ⟨[(2, 8)], 2, [25, 26], [[24, 26, 39], [24, 25, 38]]⟩,
  ⟨[(0, 7), (1, 8)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(0, 8)], 1, [20, 21], [[20, 21, 25]]⟩,
  ⟨[(2, 8)], 2, [22, 41], [[21, 22, 45], [40, 41, 45]]⟩,
  ⟨[(6, 8)], 2, [11, 17], [[11, 14, 16], [16, 17, 41]]⟩,
  ⟨[(6, 8)], 2, [15, 18], [[15, 17, 19], [18, 19, 22]]⟩,
  ⟨[(1, 8), (3, 9)], 2, [23, 27], [[23, 26, 28], [27, 28, 31]]⟩,
  ⟨[(0, 5), (1, 7), (2, 5), (3, 4), (4, 6), (5, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 8521, 16713, 17, 680823113, 2394441, 133449, 4, 68454729],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [16], [], [10], [], [], [9, 10], [], [18], [], [], [], [4], [], [], [2], [], [], [2, 3], [], [2, 3, 4, 5, 6, 7, 8, 12, 13, 14], [8], [], [], [0], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1], [18, 19], [9, 10, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 18, 19, 22, 23, 26], [9, 10, 15, 16, 20, 21], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 22, 23], [2, 3, 4, 5, 6, 7, 13, 14], [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14], [2, 3, 4, 5, 6, 7], [4, 5], [15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 26], [0, 1, 23], [2, 3, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2837


open D2837
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2837
namespace Bench.D2838
namespace D2838
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 11), (2, 12), (2, 16), (3, 4), (3, 12), (3, 17), (4, 5), (4, 17), (5, 6), (5, 13), (5, 17), (6, 7), (6, 11), (6, 13), (6, 14), (7, 8), (7, 14), (8, 9), (8, 14), (8, 15), (8, 19), (9, 10), (9, 19), (10, 18), (10, 19), (11, 12), (11, 13), (11, 14), (11, 15), (11, 16), (12, 13), (12, 17), (13, 17), (14, 15), (15, 16), (15, 18), (15, 19), (16, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [19, 21, 34], [[19, 21, 34]]⟩,
  ⟨[], 1, [35, 40], [[34, 35, 40]]⟩,
  ⟨[(1, 3)], 1, [18, 23], [[18, 21, 23]]⟩,
  ⟨[(1, 3)], 2, [22, 26], [[22, 23, 25], [25, 26, 40]]⟩,
  ⟨[], 1, [27, 43], [[26, 27, 43]]⟩,
  ⟨[], 1, [42, 45], [[42, 43, 45]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 45]]⟩,
  ⟨[(6, 7)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(5, 7)], 2, [4, 41], [[4, 5, 44], [41, 42, 44]]⟩,
  ⟨[(4, 7), (6, 8)], 2, [24, 28], [[28, 29, 31], [24, 27, 29]]⟩,
  ⟨[(2, 7), (6, 8)], 2, [36], [[35, 36, 41]]⟩,
  ⟨[(4, 6)], 2, [3, 7], [[7, 9, 36], [3, 4, 9]]⟩,
  ⟨[], 1, [8, 32], [[7, 8, 32]]⟩,
  ⟨[(0, 7)], 2, [20, 37], [[19, 20, 33], [32, 33, 37]]⟩,
  ⟨[(0, 8)], 1, [6, 11], [[6, 8, 11]]⟩,
  ⟨[(0, 8)], 2, [12, 39], [[11, 12, 38], [37, 38, 39]]⟩,
  ⟨[(7, 8)], 2, [15, 17], [[15, 16, 20], [16, 17, 39]]⟩,
  ⟨[(7, 8)], 2, [10, 13], [[13, 14, 17], [10, 12, 14]]⟩,
  ⟨[(0, 5), (1, 6), (2, 5), (3, 8), (4, 9), (5, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 265, 74825, 2139209, 71607369, 17, 4169, 4, 138716233],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [17], [], [], [], [11], [], [6], [], [], [1], [], [], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [2], [], [], [24], [], [22, 24], [], [], [], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26], [13, 14], [9], [0, 1, 3, 4, 5, 6, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 22, 23, 24, 25, 26], [10, 11], [0, 1, 3, 4, 5, 6], [4, 6], [0, 1, 3], [22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 22, 23, 24, 25, 26], [21], [15, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2838


open D2838
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2838
namespace Bench.D2845
namespace D2845
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 17), (1, 18), (2, 3), (2, 18), (3, 4), (3, 14), (3, 18), (4, 5), (4, 14), (5, 6), (5, 11), (5, 14), (5, 15), (6, 7), (6, 15), (6, 19), (7, 8), (7, 19), (8, 9), (8, 16), (8, 19), (9, 10), (9, 11), (9, 12), (9, 16), (10, 12), (10, 17), (11, 12), (11, 13), (11, 14), (11, 15), (11, 16), (12, 13), (12, 17), (13, 14), (13, 17), (13, 18), (14, 18), (15, 16), (15, 19), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 37, 39], [[36, 37, 39]]⟩,
  ⟨[(1, 2)], 1, [29, 30], [[29, 30, 37]]⟩,
  ⟨[(2, 3)], 1, [25, 27], [[25, 27, 29]]⟩,
  ⟨[(0, 3)], 2, [26, 32], [[26, 27, 31], [31, 32, 36]]⟩,
  ⟨[(1, 4)], 1, [40, 45], [[39, 40, 45]]⟩,
  ⟨[(1, 5)], 2, [33, 41], [[38, 40, 41], [32, 33, 38]]⟩,
  ⟨[(3, 5)], 1, [28, 35], [[26, 28, 35]]⟩,
  ⟨[], 1, [34, 42], [[34, 35, 42]]⟩,
  ⟨[(4, 7)], 2, [15, 16], [[14, 15, 33], [14, 16, 34]]⟩,
  ⟨[(4, 7)], 1, [43, 44], [[42, 43, 44]]⟩,
  ⟨[(5, 7)], 2, [22, 24], [[22, 23, 28], [23, 24, 44]]⟩,
  ⟨[(4, 7), (5, 8)], 2, [13, 19], [[13, 16, 18], [18, 19, 43]]⟩,
  ⟨[(2, 8)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(1, 7)], 2, [0, 5], [[4, 5, 45], [0, 2, 4]]⟩,
  ⟨[(2, 7), (5, 8)], 2, [17, 20], [[17, 19, 21], [20, 21, 24]]⟩,
  ⟨[(6, 8)], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(3, 8)], 2, [8, 10], [[9, 10, 41], [8, 9, 12]]⟩,
  ⟨[(5, 8)], 2, [3, 6], [[6, 7, 10], [3, 5, 7]]⟩,
  ⟨[(0, 2), (1, 8), (2, 9), (3, 5), (4, 5), (5, 8), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 139602249, 4294986057, 585, 67913, 9578825, 4, 33, 534857],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [8], [], [], [1], [], [], [0, 1], [], [3], [], [], [3, 4], [], [], [10], [], [], [5], [], [], [5, 6], [], [5, 6, 10, 11, 12, 13, 14, 16, 17, 18], [], [12], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [5, 6, 10, 11, 12, 13, 14, 16, 17, 18, 22], [], [3, 4, 15], [16], [5, 6, 10, 11, 13, 14, 16, 17], [5, 6, 10, 11, 12, 13, 14, 16, 17, 18, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26], [3, 4, 15, 20], [0, 1, 2, 3, 4, 7, 8, 15, 19, 20, 21], [0, 1, 2, 3, 4, 15, 19, 20], [0, 1, 2], [5, 6, 10, 11, 13, 14], [10, 11], [5, 6, 13], [7, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2845


open D2845
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2845
namespace Bench.D2846
namespace D2846
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 15), (0, 16), (1, 2), (1, 16), (2, 3), (2, 14), (2, 16), (3, 4), (3, 11), (3, 12), (3, 14), (4, 5), (4, 12), (5, 6), (5, 12), (5, 19), (6, 7), (6, 19), (7, 8), (7, 18), (7, 19), (8, 9), (8, 17), (8, 18), (9, 10), (9, 17), (10, 11), (10, 15), (10, 17), (11, 12), (11, 13), (11, 14), (11, 15), (11, 17), (12, 13), (12, 19), (13, 17), (13, 18), (13, 19), (14, 15), (14, 16), (15, 16), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[(0, 1)], 1, [3, 43], [[2, 3, 43]]⟩,
  ⟨[(0, 2)], 1, [28, 34], [[28, 29, 34]]⟩,
  ⟨[(0, 2)], 2, [33, 42], [[33, 34, 41], [41, 42, 43]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 42]]⟩,
  ⟨[(2, 4)], 2, [6, 10], [[6, 7, 12], [10, 12, 33]]⟩,
  ⟨[], 1, [11, 31], [[10, 11, 31]]⟩,
  ⟨[], 1, [32, 36], [[31, 32, 36]]⟩,
  ⟨[(0, 6)], 2, [30, 38], [[32, 35, 38], [28, 30, 35]]⟩,
  ⟨[(0, 6)], 1, [37, 40], [[36, 37, 40]]⟩,
  ⟨[(0, 6)], 2, [44, 45], [[38, 39, 44], [39, 40, 45]]⟩,
  ⟨[(6, 7)], 1, [24, 25], [[24, 25, 44]]⟩,
  ⟨[(6, 7)], 2, [20, 22], [[20, 21, 25], [21, 22, 45]]⟩,
  ⟨[(5, 7), (6, 8)], 2, [23, 26], [[26, 27, 30], [23, 24, 27]]⟩,
  ⟨[(1, 7), (2, 8)], 2, [0, 4], [[4, 5, 8], [0, 3, 5]]⟩,
  ⟨[(6, 8)], 1, [18, 19], [[18, 19, 22]]⟩,
  ⟨[(0, 8)], 2, [15, 16], [[15, 17, 19], [16, 17, 37]]⟩,
  ⟨[(4, 8)], 2, [9, 13], [[9, 11, 14], [13, 14, 16]]⟩,
  ⟨[(0, 7), (1, 6), (2, 3), (3, 8), (4, 9), (5, 9), (6, 7), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1105, 2129, 4294968401, 145, 4, 8, 18129489, 2400849, 139857],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [6], [], [], [5, 6], [], [], [], [19], [], [0], [], [0, 1], [], [], [2], [], [], [2, 4], [], [], [9], [], [8], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [7, 8], [18], [], [19, 20], [5, 6, 19, 20, 21, 22, 23, 25], [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 15, 17, 18], [17, 18], [0, 1, 3], [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 17, 18], [0, 1, 2, 3, 4, 10, 13, 14, 17, 18], [0, 1, 3, 14, 17, 18], [5, 6, 21, 23, 25], [5, 6, 21], [25], [9, 11], [2, 4, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2846


open D2846
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2846
namespace Bench.D2847
namespace D2847
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 11), (0, 12), (0, 16), (1, 2), (1, 12), (1, 17), (2, 3), (2, 17), (2, 18), (3, 4), (3, 18), (4, 5), (4, 14), (4, 18), (5, 6), (5, 14), (6, 7), (6, 11), (6, 14), (6, 15), (7, 8), (7, 15), (8, 9), (8, 15), (8, 19), (9, 10), (9, 19), (10, 16), (10, 19), (11, 12), (11, 13), (11, 14), (11, 15), (11, 16), (12, 13), (12, 17), (13, 14), (13, 17), (13, 18), (14, 18), (15, 16), (15, 19), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 3, 31], [[2, 3, 31]]⟩,
  ⟨[(1, 2)], 1, [0, 6], [[0, 3, 6]]⟩,
  ⟨[], 1, [7, 37], [[6, 7, 37]]⟩,
  ⟨[(1, 3)], 2, [32, 39], [[36, 37, 39], [31, 32, 36]]⟩,
  ⟨[(0, 4)], 1, [4, 35], [[2, 4, 35]]⟩,
  ⟨[(4, 5)], 1, [29], [[1, 4, 29]]⟩,
  ⟨[], 1, [30, 44], [[29, 30, 44]]⟩,
  ⟨[(4, 5)], 2, [34, 43], [[34, 35, 42], [42, 43, 44]]⟩,
  ⟨[(1, 6)], 1, [5, 9], [[5, 7, 9]]⟩,
  ⟨[(0, 6)], 2, [10, 40], [[39, 40, 45], [9, 10, 45]]⟩,
  ⟨[(3, 6)], 2, [33, 41], [[32, 33, 38], [38, 40, 41]]⟩,
  ⟨[(4, 7)], 1, [27, 28], [[27, 28, 30]]⟩,
  ⟨[(1, 7)], 2, [24, 25], [[24, 26, 28], [25, 26, 43]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 25]]⟩,
  ⟨[(5, 8)], 2, [18, 19], [[18, 21, 23], [19, 21, 34]]⟩,
  ⟨[(6, 8)], 2, [20], [[19, 20, 33]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 20]]⟩,
  ⟨[(4, 8)], 2, [13, 15], [[13, 14, 17], [14, 15, 41]]⟩,
  ⟨[(3, 8)], 2, [8, 11], [[11, 12, 15], [8, 10, 12]]⟩,
  ⟨[(0, 2), (1, 2), (2, 8), (3, 9), (4, 9), (5, 9), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 4294967300, 18721, 2173217, 16, 129, 1057, 71641377],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [], [25], [], [], [16], [], [], [1], [], [], [0, 1], [], [2], [], [0, 1, 2, 3, 4, 5, 12, 13, 14, 15, 16, 22, 23, 24, 25, 26], [2, 4], [], [], [6], [], [6, 8], [], [], [9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26], [9, 11], [26], [], [0, 1, 3, 12, 13, 14, 15, 16, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 7, 12, 13, 14, 15, 16, 22, 23, 24, 25, 26], [21], [23, 26], [24, 25], [0, 1, 3, 13, 14, 15, 16, 22, 23, 24, 25, 26], [22, 23, 24, 25, 26], [14, 15, 16, 22, 23, 24, 25, 26], [0, 1, 3], [0, 1, 2, 3, 4, 5, 7, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26], [6, 8, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26], [15, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2847


open D2847
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2847
namespace Bench.D5068
namespace D5068
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 16), (1, 2), (1, 11), (1, 16), (2, 3), (2, 11), (3, 4), (3, 11), (3, 15), (4, 5), (4, 15), (5, 6), (5, 15), (5, 17), (6, 7), (6, 17), (7, 8), (7, 13), (7, 14), (7, 17), (8, 9), (8, 12), (8, 13), (8, 18), (9, 10), (9, 18), (10, 16), (10, 18), (11, 12), (11, 13), (11, 14), (11, 15), (11, 16), (12, 13), (12, 16), (12, 18), (13, 14), (14, 15), (14, 17), (15, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [30, 31, 35], [[30, 31, 35]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 35]]⟩,
  ⟨[(0, 3)], 1, [34, 36], [[30, 34, 36]]⟩,
  ⟨[(2, 3)], 2, [25, 42], [[23, 25, 37], [36, 37, 42]]⟩,
  ⟨[], 1, [28, 29], [[28, 29, 42]]⟩,
  ⟨[(3, 4)], 2, [22, 26], [[26, 27, 29], [22, 25, 27]]⟩,
  ⟨[(0, 5)], 1, [18, 19], [[18, 19, 24]]⟩,
  ⟨[(1, 5)], 2, [20, 32], [[31, 32, 38], [19, 20, 38]]⟩,
  ⟨[], 1, [33, 39], [[32, 33, 39]]⟩,
  ⟨[(5, 6)], 2, [21, 41], [[39, 40, 41], [20, 21, 40]]⟩,
  ⟨[(3, 7)], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(2, 6)], 2, [0, 4], [[0, 2, 5], [4, 5, 34]]⟩,
  ⟨[(5, 7)], 1, [9, 10], [[9, 10, 33]]⟩,
  ⟨[(5, 8)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(3, 8)], 1, [14, 15], [[14, 15, 41]]⟩,
  ⟨[(5, 9)], 2, [8, 11], [[8, 10, 12], [11, 12, 14]]⟩,
  ⟨[(2, 8), (5, 9)], 2, [13, 16], [[16, 17, 21], [13, 15, 17]]⟩,
  ⟨[(0, 6), (1, 7), (2, 3), (4, 5), (5, 8), (6, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 8726857, 600393, 1124681, 1097, 4, 35145, 33892681],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [8], [], [6], [], [5, 6], [], [], [2], [], [2, 3], [], [], [1], [], [], [], [0, 1], [], [], [16], [], [], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13], [5, 6, 7], [8, 9], [16, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 22, 23, 24], [20], [15], [0, 1, 2, 3, 4, 11, 12], [0, 1, 12], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5068


open D5068
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5068
namespace Bench.D5461
namespace D5461
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 16), (1, 17), (2, 3), (2, 15), (2, 16), (3, 4), (3, 15), (4, 5), (4, 11), (4, 15), (5, 6), (5, 11), (5, 14), (6, 7), (6, 14), (7, 8), (7, 13), (7, 14), (8, 9), (8, 12), (8, 13), (8, 18), (9, 10), (9, 18), (10, 17), (10, 18), (11, 12), (11, 13), (11, 14), (11, 15), (11, 16), (11, 17), (12, 13), (12, 17), (12, 18), (13, 14), (15, 16), (16, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [30, 35, 37], [[30, 35, 37]]⟩,
  ⟨[(0, 2)], 1, [31, 36], [[30, 31, 36]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 36]]⟩,
  ⟨[(0, 4)], 2, [25, 42], [[23, 25, 38], [37, 38, 42]]⟩,
  ⟨[(3, 4)], 1, [22, 27], [[22, 25, 27]]⟩,
  ⟨[(3, 4)], 2, [26, 28], [[26, 27, 29], [28, 29, 42]]⟩,
  ⟨[], 1, [2], [[1, 2, 28]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(1, 5)], 2, [4, 34], [[34, 35, 41], [4, 5, 41]]⟩,
  ⟨[(2, 6)], 1, [32, 39], [[31, 32, 39]]⟩,
  ⟨[(0, 6)], 2, [19, 21], [[19, 20, 24], [20, 21, 39]]⟩,
  ⟨[(5, 7)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(2, 7)], 2, [7, 33], [[7, 8, 40], [33, 34, 40]]⟩,
  ⟨[(0, 8)], 1, [15, 16], [[15, 16, 32]]⟩,
  ⟨[(5, 8)], 2, [14, 17], [[14, 16, 18], [17, 18, 21]]⟩,
  ⟨[(0, 8), (5, 9)], 2, [11, 13], [[11, 12, 15], [12, 13, 33]]⟩,
  ⟨[(7, 8)], 2, [6, 9], [[6, 7, 10], [9, 10, 13]]⟩,
  ⟨[(0, 1), (1, 2), (2, 8), (3, 9), (4, 7), (5, 8), (6, 8), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 9062985, 1198665, 68169, 137, 17, 4, 34228809],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [15], [], [], [9], [], [0], [], [], [0, 1], [], [2], [], [], [4], [], [], [4, 5], [], [], [10], [], [], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24], [17, 19], [2, 4, 5, 6, 10, 11, 12, 22, 23], [2, 4, 5, 6, 11, 12], [2, 6], [0, 1, 3], [0, 1, 3, 7, 8, 9], [0, 1, 3, 7, 8, 9, 13, 14, 15], [10, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22, 23, 24], [20], [4, 5, 11], [7, 9], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5461


open D5461
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5461
noncomputable def D2629seed1_0 := weave 16 Bench.D2629.init Bench.D2837.init
noncomputable def D2629seed1_1 := weave 16 Bench.D2838.init Bench.D2845.init
noncomputable def D2629seed1_2 := weave 16 Bench.D2846.init Bench.D2847.init
noncomputable def D2629seed1_3 := weave 16 Bench.D5068.init Bench.D5461.init
noncomputable def D2629seed2_0 := weave 17 D2629seed1_0 D2629seed1_1
noncomputable def D2629seed2_1 := weave 17 D2629seed1_2 D2629seed1_3
noncomputable def D2629seed3_0 := weave 18 D2629seed2_0 D2629seed2_1
theorem D2629v0 : Verified Wide11x3.dims Wide11x3.wires D2629seed3_0 0 D2629seed3_0 := start _ _ _
theorem D2629ck8 : checkChunk Wide11x3.dims Wide11x3.wires (validMask Wide11x3.dims) 8 D2629seed3_0 = true := by decide +kernel
theorem D2629v8 : Verified Wide11x3.dims Wide11x3.wires D2629seed3_0 8 (validMask Wide11x3.dims) := chunk_verified (n:=8) Wide11x3.good Wide11x3.perm D2629v0 D2629ck8
theorem D2629split3_0 : Full Wide11x2.dims Wide11x2.wires D2629seed2_0 8 ∧ Full Wide11x2.dims Wide11x2.wires D2629seed2_1 8 :=
  split_batch (n:=18) Wide11x2.good Wide11x3.good Wide11x3.mapped rfl D2629v8
theorem D2629split2_0 : Full Wide11x1.dims Wide11x1.wires D2629seed1_0 8 ∧ Full Wide11x1.dims Wide11x1.wires D2629seed1_1 8 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D2629split3_0.1
theorem D2629split2_1 : Full Wide11x1.dims Wide11x1.wires D2629seed1_2 8 ∧ Full Wide11x1.dims Wide11x1.wires D2629seed1_3 8 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D2629split3_0.2
theorem D2629split1_0 : Full gs net Bench.D2629.init 8 ∧ Full gs net Bench.D2837.init 8 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D2629split2_0.1
theorem D2629split1_1 : Full gs net Bench.D2838.init 8 ∧ Full gs net Bench.D2845.init 8 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D2629split2_0.2
theorem D2629split1_2 : Full gs net Bench.D2846.init 8 ∧ Full gs net Bench.D2847.init 8 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D2629split2_1.1
theorem D2629split1_3 : Full gs net Bench.D5068.init 8 ∧ Full gs net Bench.D5461.init 8 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D2629split2_1.2
theorem Bench.D2629.result : Certified Bench.D2629.D2629.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2629.program_ok routing D2629split1_0.1
#print axioms Bench.D2629.result
theorem Bench.D2837.result : Certified Bench.D2837.D2837.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2837.program_ok routing D2629split1_0.2
#print axioms Bench.D2837.result
theorem Bench.D2838.result : Certified Bench.D2838.D2838.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2838.program_ok routing D2629split1_1.1
#print axioms Bench.D2838.result
theorem Bench.D2845.result : Certified Bench.D2845.D2845.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2845.program_ok routing D2629split1_1.2
#print axioms Bench.D2845.result
theorem Bench.D2846.result : Certified Bench.D2846.D2846.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2846.program_ok routing D2629split1_2.1
#print axioms Bench.D2846.result
theorem Bench.D2847.result : Certified Bench.D2847.D2847.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2847.program_ok routing D2629split1_2.2
#print axioms Bench.D2847.result
theorem Bench.D5068.result : Certified Bench.D5068.D5068.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5068.program_ok routing D2629split1_3.1
#print axioms Bench.D5068.result
theorem Bench.D5461.result : Certified Bench.D5461.D5461.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5461.program_ok routing D2629split1_3.2
#print axioms Bench.D5461.result
