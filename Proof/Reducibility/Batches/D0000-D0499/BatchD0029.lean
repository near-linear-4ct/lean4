import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0029
namespace D0029
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 12), (2, 14), (2, 17), (2, 19), (3, 4), (3, 17), (4, 5), (4, 15), (4, 17), (5, 6), (5, 15), (6, 7), (6, 15), (6, 16), (7, 8), (7, 13), (7, 16), (8, 9), (8, 13), (9, 10), (9, 12), (9, 13), (9, 18), (10, 11), (10, 18), (11, 18), (11, 20), (12, 13), (12, 14), (12, 18), (12, 19), (13, 14), (13, 16), (14, 15), (14, 16), (14, 17), (15, 16), (15, 17), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [27, 29, 36], [[27, 29, 36]]⟩,
  ⟨[(1, 2)], 1, [26, 31], [[26, 29, 31]]⟩,
  ⟨[(1, 3)], 1, [37, 45], [[36, 37, 45]]⟩,
  ⟨[(1, 4)], 1, [30, 32], [[30, 31, 32]]⟩,
  ⟨[(1, 4)], 2, [33, 47], [[45, 46, 47], [32, 33, 46]]⟩,
  ⟨[(3, 5)], 1, [7, 10], [[7, 10, 37]]⟩,
  ⟨[(3, 5)], 2, [3, 5], [[3, 4, 10], [4, 5, 47]]⟩,
  ⟨[(4, 6)], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(4, 5)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(0, 5)], 1, [28, 34], [[27, 28, 34]]⟩,
  ⟨[(3, 5)], 2, [8, 38], [[34, 35, 38], [7, 8, 35]]⟩,
  ⟨[(5, 6)], 1, [9, 42], [[8, 9, 42]]⟩,
  ⟨[], 1, [40, 44], [[40, 42, 44]]⟩,
  ⟨[(5, 8)], 2, [39, 43], [[40, 41, 43], [38, 39, 41]]⟩,
  ⟨[(6, 8)], 1, [6, 12], [[6, 9, 12]]⟩,
  ⟨[(5, 8)], 2, [11, 14], [[11, 12, 15], [14, 15, 44]]⟩,
  ⟨[(7, 9)], 1, [22, 23], [[22, 23, 39]]⟩,
  ⟨[(6, 9)], 2, [18, 19], [[18, 20, 23], [19, 20, 43]]⟩,
  ⟨[(3, 9), (6, 10)], 2, [21, 24], [[21, 22, 25], [24, 25, 28]]⟩,
  ⟨[(6, 9), (7, 10)], 2, [13, 16], [[16, 17, 19], [13, 14, 17]]⟩,
  ⟨[(1, 4), (2, 5), (3, 8), (4, 9), (5, 10), (6, 8), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 4532297, 265, 18505, 1124425, 521, 556083273, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [17], [], [], [], [], [19], [], [9], [], [], [7, 9], [], [1], [], [0, 1], [], [], [], [4], [], [2], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [2, 3], [], [], [26], [24, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 27], [19, 21], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [4, 6], [7, 8, 9, 12, 13], [0, 1, 5, 7, 8, 9, 10, 12, 13], [13], [0, 1, 5], [7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 25, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 25, 27], [17, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0029


open D0029
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0029
namespace Bench.D0154
namespace D0154
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 15), (1, 2), (1, 12), (1, 15), (1, 19), (2, 3), (2, 12), (2, 13), (3, 4), (3, 13), (4, 5), (4, 13), (4, 14), (5, 6), (5, 14), (6, 7), (6, 14), (6, 18), (7, 8), (7, 17), (7, 18), (8, 9), (8, 17), (9, 10), (9, 16), (9, 17), (10, 11), (10, 16), (11, 15), (11, 16), (12, 13), (12, 17), (12, 18), (12, 19), (13, 14), (13, 18), (14, 18), (15, 16), (15, 19), (16, 17), (16, 19), (17, 18), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [41, 42, 44], [[41, 42, 44]]⟩,
  ⟨[], 1, [33, 35], [[33, 35, 44]]⟩,
  ⟨[(2, 3)], 1, [34, 43], [[33, 34, 43]]⟩,
  ⟨[(0, 4)], 1, [26, 27], [[26, 27, 41]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[(0, 5)], 2, [20, 22], [[20, 21, 24], [21, 22, 43]]⟩,
  ⟨[(1, 6)], 1, [39, 40], [[39, 40, 42]]⟩,
  ⟨[(2, 6)], 2, [4, 5], [[5, 6, 40], [4, 6, 35]]⟩,
  ⟨[(2, 7)], 1, [30, 31], [[30, 31, 39]]⟩,
  ⟨[(4, 7)], 2, [25, 28], [[25, 26, 29], [28, 29, 31]]⟩,
  ⟨[(4, 8)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(2, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(3, 7)], 1, [32, 37], [[32, 34, 37]]⟩,
  ⟨[(6, 8)], 2, [3, 9], [[8, 9, 32], [3, 4, 8]]⟩,
  ⟨[(1, 8)], 1, [17, 19], [[17, 19, 22]]⟩,
  ⟨[(6, 8)], 2, [18, 36], [[18, 19, 38], [36, 37, 38]]⟩,
  ⟨[(1, 9)], 1, [7, 11], [[7, 9, 11]]⟩,
  ⟨[(1, 9)], 2, [10, 14], [[10, 11, 13], [13, 14, 36]]⟩,
  ⟨[(8, 9)], 2, [12, 15], [[12, 14, 16], [15, 16, 18]]⟩,
  ⟨[(0, 3), (1, 7), (2, 7), (3, 8), (4, 9), (5, 10), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 521, 17545, 4, 76715145, 2266249, 562313, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [11], [], [], [9], [], [], [4], [], [2, 4], [], [], [0], [], [0, 1], [], [], [], [7], [], [19], [], [], [19, 21], [], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [13, 14], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 20, 23], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10], [17], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6], [0, 1, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [11, 16], [19, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 19, 20, 21, 22, 23, 24, 25], [7, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 20, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0154


open D0154
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0154
namespace Bench.D0156
namespace D0156
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 15), (1, 16), (1, 19), (2, 3), (2, 16), (3, 4), (3, 13), (3, 16), (4, 5), (4, 13), (4, 14), (5, 6), (5, 14), (6, 7), (6, 12), (6, 14), (7, 8), (7, 12), (8, 9), (8, 12), (8, 17), (9, 10), (9, 17), (9, 18), (10, 11), (10, 18), (11, 18), (11, 19), (12, 13), (12, 14), (12, 17), (13, 14), (13, 16), (13, 17), (15, 16), (15, 17), (15, 18), (15, 19), (16, 17), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [10, 11, 36], [[10, 11, 36]]⟩,
  ⟨[(1, 2)], 1, [7, 8], [[7, 8, 11]]⟩,
  ⟨[], 1, [3, 5], [[3, 5, 8]]⟩,
  ⟨[], 1, [4, 38], [[4, 5, 38]]⟩,
  ⟨[(1, 4)], 2, [37, 39], [[36, 37, 42], [38, 39, 42]]⟩,
  ⟨[(1, 5)], 1, [6, 41], [[4, 6, 41]]⟩,
  ⟨[(5, 6)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(5, 6)], 2, [30, 40], [[40, 41, 44], [30, 31, 44]]⟩,
  ⟨[(1, 6)], 2, [43], [[39, 40, 43]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 43]]⟩,
  ⟨[(6, 7)], 1, [22, 24], [[22, 24, 26]]⟩,
  ⟨[(4, 7)], 2, [23, 32], [[23, 24, 34], [32, 34, 37]]⟩,
  ⟨[(1, 7), (6, 8)], 2, [25, 28], [[28, 29, 30], [25, 27, 29]]⟩,
  ⟨[(1, 8)], 1, [20, 21], [[20, 21, 23]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 21]]⟩,
  ⟨[(6, 9)], 2, [19, 35], [[32, 33, 35], [18, 19, 33]]⟩,
  ⟨[(0, 9)], 2, [9, 14], [[9, 10, 13], [13, 14, 35]]⟩,
  ⟨[(0, 9)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(0, 5), (1, 3), (3, 5), (4, 9), (5, 10), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[299657, 1161, 17033, 17, 33, 17994377, 139629193, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [], [18], [], [23], [], [], [23, 24], [], [2], [], [], [0], [], [], [0, 1], [], [6], [], [6, 7], [], [], [12], [], [], [9], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5], [0, 1, 5], [6, 7, 10], [2, 3], [23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11], [22], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 20, 21, 22, 23, 24, 25], [18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 20, 23, 24, 25], [12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0156


open D0156
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0156
namespace Bench.D0160
namespace D0160
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 16), (1, 19), (2, 3), (2, 13), (2, 16), (3, 4), (3, 13), (4, 5), (4, 13), (4, 18), (5, 6), (5, 17), (5, 18), (6, 7), (6, 17), (7, 8), (7, 12), (7, 17), (8, 9), (8, 12), (8, 15), (9, 10), (9, 14), (9, 15), (10, 11), (10, 14), (11, 14), (11, 19), (12, 15), (12, 17), (12, 18), (13, 15), (13, 16), (13, 18), (14, 15), (14, 16), (14, 19), (15, 16), (15, 18), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 44], [[33, 34, 44]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 44]]⟩,
  ⟨[(2, 3)], 1, [14, 18], [[14, 15, 18]]⟩,
  ⟨[(0, 3)], 2, [17, 20], [[17, 18, 21], [20, 21, 33]]⟩,
  ⟨[(1, 4)], 1, [32, 42], [[32, 34, 42]]⟩,
  ⟨[], 1, [35, 37], [[35, 37, 42]]⟩,
  ⟨[(2, 5)], 2, [11, 12], [[12, 13, 37], [11, 13, 16]]⟩,
  ⟨[(1, 5), (4, 6)], 2, [19, 24], [[19, 20, 23], [23, 24, 32]]⟩,
  ⟨[(2, 6)], 1, [36, 41], [[35, 36, 41]]⟩,
  ⟨[(2, 7)], 1, [22, 27], [[22, 24, 27]]⟩,
  ⟨[(2, 7)], 2, [26, 39], [[26, 27, 38], [38, 39, 41]]⟩,
  ⟨[(6, 8)], 1, [7, 8], [[7, 8, 36]]⟩,
  ⟨[(4, 9)], 2, [6, 9], [[6, 7, 10], [9, 10, 12]]⟩,
  ⟨[(6, 9)], 1, [40, 43], [[39, 40, 43]]⟩,
  ⟨[(4, 9)], 2, [3, 5], [[4, 5, 43], [3, 4, 8]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(4, 10)], 2, [30], [[30, 31, 40]]⟩,
  ⟨[(7, 9)], 2, [25, 28], [[28, 29, 30], [25, 26, 29]]⟩,
  ⟨[(0, 4), (1, 7), (2, 8), (3, 6), (4, 7), (5, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1198665, 137, 71977545, 17451593, 17, 35401, 8777, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [4], [], [], [6], [], [8], [], [8, 9], [], [], [], [18], [], [23], [], [], [21, 23], [], [15], [], [], [], [13], [], [1], [0, 1], [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [15, 16], [21, 22, 23], [18, 21, 22, 23, 24, 25], [8, 9, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [6, 10], [8, 9, 17], [11, 13], [6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [6, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [15, 16, 18, 20, 21, 22, 23, 24, 25], [4, 5], [18, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0160


open D0160
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0160
namespace Bench.D0161
namespace D0161
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 16), (1, 19), (2, 3), (2, 15), (2, 16), (3, 4), (3, 14), (3, 15), (4, 5), (4, 14), (5, 6), (5, 12), (5, 14), (6, 7), (6, 12), (7, 8), (7, 12), (7, 17), (8, 9), (8, 17), (9, 10), (9, 13), (9, 17), (9, 18), (10, 11), (10, 13), (11, 13), (11, 19), (12, 14), (12, 17), (12, 18), (13, 15), (13, 16), (13, 18), (13, 19), (14, 15), (14, 18), (15, 16), (15, 18), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 4, 8], [[3, 4, 8]]⟩,
  ⟨[], 1, [7, 41], [[7, 8, 41]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 41]]⟩,
  ⟨[(1, 3)], 2, [5, 38], [[36, 38, 43], [4, 5, 43]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 38]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(3, 4)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(1, 4)], 1, [37, 42], [[35, 37, 42]]⟩,
  ⟨[(4, 5)], 1, [25, 27], [[25, 27, 37]]⟩,
  ⟨[], 1, [26, 44], [[26, 27, 44]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 44]]⟩,
  ⟨[(4, 7)], 2, [32, 39], [[32, 34, 40], [39, 40, 42]]⟩,
  ⟨[(6, 8)], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[(4, 8)], 2, [19, 20], [[19, 21, 23], [20, 21, 33]]⟩,
  ⟨[(2, 8), (6, 9)], 2, [6, 10], [[6, 7, 11], [10, 11, 39]]⟩,
  ⟨[(3, 8), (5, 9)], 2, [24, 28], [[24, 25, 29], [28, 29, 30]]⟩,
  ⟨[(5, 9)], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[(7, 9)], 2, [12, 15], [[15, 16, 32], [12, 13, 16]]⟩,
  ⟨[(6, 9)], 2, [14, 17], [[14, 15, 18], [17, 18, 20]]⟩,
  ⟨[(0, 1), (2, 3), (3, 7), (4, 6), (5, 9), (6, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37449, 38425161, 1097, 137, 17, 2249289, 139088457, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [18], [], [], [25], [], [], [7], [], [4], [], [], [3, 4], [], [0], [], [0, 1], [], [], [9], [], [], [9, 11], [], [], [5], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25], [2, 3, 4], [0, 1, 10], [0, 1, 9, 10, 11, 14, 15], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 23, 24, 25], [16], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25], [7, 8], [0, 1, 2, 3, 4, 9, 10, 11, 12, 14, 15], [24, 25], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15], [18, 22], [9, 11, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0161


open D0161
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0161
namespace Bench.D0162
namespace D0162
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 18), (1, 19), (2, 3), (2, 17), (2, 19), (3, 4), (3, 17), (4, 5), (4, 13), (4, 17), (5, 6), (5, 13), (5, 14), (6, 7), (6, 14), (7, 8), (7, 14), (7, 15), (8, 9), (8, 15), (9, 10), (9, 12), (9, 15), (10, 11), (10, 12), (10, 16), (11, 16), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (13, 14), (13, 16), (13, 17), (14, 15), (16, 17), (16, 18), (16, 19), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 41], [[30, 31, 41]]⟩,
  ⟨[], 1, [42, 44], [[41, 42, 44]]⟩,
  ⟨[(0, 2)], 2, [0, 5], [[4, 5, 44], [0, 2, 4]]⟩,
  ⟨[(0, 3)], 1, [40, 43], [[40, 42, 43]]⟩,
  ⟨[(0, 3)], 2, [3, 7], [[3, 5, 8], [7, 8, 43]]⟩,
  ⟨[(1, 4)], 1, [27, 29], [[27, 29, 30]]⟩,
  ⟨[], 1, [28, 35], [[28, 29, 35]]⟩,
  ⟨[(0, 5)], 2, [32, 38], [[37, 38, 40], [32, 35, 37]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 38]]⟩,
  ⟨[(5, 7)], 1, [33, 36], [[32, 33, 36]]⟩,
  ⟨[(6, 7)], 2, [11, 16], [[15, 16, 36], [11, 12, 15]]⟩,
  ⟨[(1, 7), (5, 8)], 2, [6, 9], [[6, 7, 10], [9, 10, 13]]⟩,
  ⟨[(5, 8)], 1, [14, 18], [[14, 16, 18]]⟩,
  ⟨[], 1, [17, 20], [[17, 18, 20]]⟩,
  ⟨[(6, 9)], 2, [21, 34], [[33, 34, 39], [20, 21, 39]]⟩,
  ⟨[(0, 9)], 2, [24, 26], [[24, 25, 28], [25, 26, 34]]⟩,
  ⟨[(0, 9)], 2, [19, 22], [[19, 21, 23], [22, 23, 26]]⟩,
  ⟨[(0, 2), (1, 3), (2, 7), (3, 5), (4, 5), (5, 8), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[38423113, 4681, 68169, 2247241, 558516809, 137, 4, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [22], [], [], [], [18], [], [8], [], [], [8, 9], [], [11], [], [], [7], [], [6, 7], [], [], [0], [], [], [0, 1], [], [2], [], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 3, 4, 5, 6, 7, 10, 11, 12], [0, 1, 3, 4, 5, 6, 7], [0, 1, 3], [2, 16], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 15, 16], [8, 9, 13], [5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20], [18, 19], [21, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0162


open D0162
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0162
namespace Bench.D0166
namespace D0166
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 12), (1, 2), (1, 12), (1, 16), (2, 3), (2, 16), (2, 18), (3, 4), (3, 18), (4, 5), (4, 17), (4, 18), (5, 6), (5, 17), (6, 7), (6, 14), (6, 17), (7, 8), (7, 14), (7, 19), (8, 9), (8, 15), (8, 19), (9, 10), (9, 13), (9, 15), (10, 11), (10, 13), (11, 12), (11, 13), (12, 13), (12, 15), (12, 16), (13, 15), (14, 16), (14, 17), (14, 18), (14, 19), (15, 16), (15, 19), (16, 18), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [20, 21, 39], [[20, 21, 39]]⟩,
  ⟨[(1, 2)], 1, [19, 24], [[19, 21, 24]]⟩,
  ⟨[(1, 3)], 1, [36, 43], [[36, 39, 43]]⟩,
  ⟨[(1, 3)], 2, [23, 40], [[40, 41, 43], [23, 24, 41]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 40]]⟩,
  ⟨[(4, 5)], 1, [32, 35], [[32, 33, 35]]⟩,
  ⟨[(3, 5)], 2, [22, 26], [[26, 27, 35], [22, 23, 27]]⟩,
  ⟨[(3, 6)], 1, [30, 31], [[30, 31, 32]]⟩,
  ⟨[(3, 6)], 2, [25, 28], [[28, 29, 31], [25, 26, 29]]⟩,
  ⟨[(3, 7)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(4, 6)], 2, [0, 5], [[0, 2, 4], [4, 5, 34]]⟩,
  ⟨[], 1, [3, 7], [[3, 5, 7]]⟩,
  ⟨[(1, 7)], 2, [8, 38], [[36, 38, 42], [7, 8, 42]]⟩,
  ⟨[(0, 8)], 1, [16, 17], [[16, 17, 20]]⟩,
  ⟨[(0, 8)], 2, [18, 44], [[37, 38, 44], [17, 18, 37]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 44]]⟩,
  ⟨[(8, 10)], 2, [11, 14], [[14, 15, 18], [11, 12, 15]]⟩,
  ⟨[(7, 9), (8, 10)], 2, [6, 9], [[6, 8, 10], [9, 10, 13]]⟩,
  ⟨[(0, 6), (2, 9), (3, 10), (4, 7), (5, 8), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 71912009, 150089, 8997449, 33, 4681, 265, 2181705],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [11], [], [], [10], [], [], [0], [], [], [0, 1], [], [3], [], [], [2, 3], [], [7], [], [], [], [24], [], [], [18], [], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 20, 21, 22, 23, 24, 25], [11, 12], [17, 18], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10], [2, 3, 6], [0, 1, 2, 3, 4, 5, 6], [7, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 21, 22, 23, 24, 25], [22, 24], [9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 25], [0, 1, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0166


open D0166
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0166
namespace Bench.D0167
namespace D0167
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 17), (1, 18), (2, 3), (2, 18), (3, 4), (3, 15), (3, 18), (4, 5), (4, 15), (5, 6), (5, 13), (5, 15), (5, 16), (6, 7), (6, 13), (7, 8), (7, 12), (7, 13), (8, 9), (8, 12), (9, 10), (9, 12), (9, 14), (10, 11), (10, 14), (10, 19), (11, 17), (11, 19), (12, 13), (12, 14), (13, 14), (13, 16), (14, 16), (14, 19), (15, 16), (15, 18), (16, 17), (16, 18), (16, 19), (17, 18), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 35, 36], [[34, 35, 36]]⟩,
  ⟨[(1, 2)], 1, [14, 16], [[14, 16, 35]]⟩,
  ⟨[(2, 3)], 1, [13, 18], [[13, 14, 18]]⟩,
  ⟨[(0, 4)], 1, [32, 33], [[32, 33, 34]]⟩,
  ⟨[(0, 5)], 2, [17, 20], [[17, 18, 21], [20, 21, 32]]⟩,
  ⟨[(0, 5)], 1, [25, 26], [[25, 26, 33]]⟩,
  ⟨[], 1, [24, 28], [[24, 26, 28]]⟩,
  ⟨[(1, 6)], 2, [29, 42], [[28, 29, 37], [36, 37, 42]]⟩,
  ⟨[(2, 7)], 1, [15, 38], [[15, 16, 38]]⟩,
  ⟨[], 1, [39, 41], [[38, 39, 41]]⟩,
  ⟨[(2, 8)], 2, [43, 44], [[40, 42, 44], [40, 41, 43]]⟩,
  ⟨[(0, 8), (5, 9)], 2, [19, 22], [[22, 23, 25], [19, 20, 23]]⟩,
  ⟨[(5, 8), (6, 9)], 2, [27, 30], [[27, 29, 31], [30, 31, 44]]⟩,
  ⟨[], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(0, 8)], 2, [0, 5], [[4, 5, 43], [0, 2, 4]]⟩,
  ⟨[], 1, [3, 7], [[3, 5, 7]]⟩,
  ⟨[(2, 9)], 2, [6, 9], [[9, 10, 39], [6, 7, 10]]⟩,
  ⟨[(7, 9)], 2, [8, 11], [[8, 9, 12], [11, 12, 15]]⟩,
  ⟨[(0, 8), (1, 2), (2, 7), (3, 9), (4, 10), (5, 9), (6, 10), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1190217, 18761, 71969097, 585, 67913, 4, 33, 558508361],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [6], [], [], [4], [], [], [3, 4], [], [0], [], [], [0, 1], [], [], [23], [], [], [20, 23], [], [11], [], [10, 11], [], [], [18], [], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [8], [20, 21, 23], [10, 11, 19], [10, 11, 19, 20, 21, 22, 23], [24], [10, 11, 19, 20, 21, 22, 23, 24, 25], [16, 18], [0, 1, 15], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 13, 14, 15], [0, 1, 2, 3, 4, 14, 15], [10, 11, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [5, 6], [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0167


open D0167
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0167
noncomputable def D0029seed1_0 := weave 18 Bench.D0029.init Bench.D0154.init
noncomputable def D0029seed1_1 := weave 18 Bench.D0156.init Bench.D0160.init
noncomputable def D0029seed1_2 := weave 18 Bench.D0161.init Bench.D0162.init
noncomputable def D0029seed1_3 := weave 18 Bench.D0166.init Bench.D0167.init
noncomputable def D0029seed2_0 := weave 19 D0029seed1_0 D0029seed1_1
noncomputable def D0029seed2_1 := weave 19 D0029seed1_2 D0029seed1_3
noncomputable def D0029seed3_0 := weave 20 D0029seed2_0 D0029seed2_1
theorem D0029v0 : Verified Wide12x3.dims Wide12x3.wires D0029seed3_0 0 D0029seed3_0 := start _ _ _
theorem D0029ck10 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 10 D0029seed3_0 = true := by decide +kernel
theorem D0029v10 : Verified Wide12x3.dims Wide12x3.wires D0029seed3_0 10 (validMask Wide12x3.dims) := chunk_verified (n:=10) Wide12x3.good Wide12x3.perm D0029v0 D0029ck10
theorem D0029split3_0 : Full Wide12x2.dims Wide12x2.wires D0029seed2_0 10 ∧ Full Wide12x2.dims Wide12x2.wires D0029seed2_1 10 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0029v10
theorem D0029split2_0 : Full Wide12x1.dims Wide12x1.wires D0029seed1_0 10 ∧ Full Wide12x1.dims Wide12x1.wires D0029seed1_1 10 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0029split3_0.1
theorem D0029split2_1 : Full Wide12x1.dims Wide12x1.wires D0029seed1_2 10 ∧ Full Wide12x1.dims Wide12x1.wires D0029seed1_3 10 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0029split3_0.2
theorem D0029split1_0 : Full gs net Bench.D0029.init 10 ∧ Full gs net Bench.D0154.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0029split2_0.1
theorem D0029split1_1 : Full gs net Bench.D0156.init 10 ∧ Full gs net Bench.D0160.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0029split2_0.2
theorem D0029split1_2 : Full gs net Bench.D0161.init 10 ∧ Full gs net Bench.D0162.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0029split2_1.1
theorem D0029split1_3 : Full gs net Bench.D0166.init 10 ∧ Full gs net Bench.D0167.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0029split2_1.2
theorem Bench.D0029.result : Certified Bench.D0029.D0029.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0029.program_ok routing D0029split1_0.1
#print axioms Bench.D0029.result
theorem Bench.D0154.result : Certified Bench.D0154.D0154.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0154.program_ok routing D0029split1_0.2
#print axioms Bench.D0154.result
theorem Bench.D0156.result : Certified Bench.D0156.D0156.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0156.program_ok routing D0029split1_1.1
#print axioms Bench.D0156.result
theorem Bench.D0160.result : Certified Bench.D0160.D0160.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0160.program_ok routing D0029split1_1.2
#print axioms Bench.D0160.result
theorem Bench.D0161.result : Certified Bench.D0161.D0161.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0161.program_ok routing D0029split1_2.1
#print axioms Bench.D0161.result
theorem Bench.D0162.result : Certified Bench.D0162.D0162.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0162.program_ok routing D0029split1_2.2
#print axioms Bench.D0162.result
theorem Bench.D0166.result : Certified Bench.D0166.D0166.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0166.program_ok routing D0029split1_3.1
#print axioms Bench.D0166.result
theorem Bench.D0167.result : Certified Bench.D0167.D0167.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0167.program_ok routing D0029split1_3.2
#print axioms Bench.D0167.result
