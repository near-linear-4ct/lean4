import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0332
namespace D0332
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 16), (1, 19), (2, 3), (2, 15), (2, 16), (3, 4), (3, 15), (4, 5), (4, 15), (4, 18), (5, 6), (5, 17), (5, 18), (6, 7), (6, 17), (7, 8), (7, 12), (7, 17), (8, 9), (8, 12), (8, 13), (9, 10), (9, 13), (9, 14), (10, 11), (10, 14), (11, 14), (11, 19), (12, 13), (12, 17), (12, 18), (13, 14), (13, 16), (13, 18), (14, 16), (14, 19), (15, 16), (15, 18), (16, 18), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 39, 43], [[38, 39, 43]]⟩,
  ⟨[(0, 2)], 1, [35, 36], [[35, 36, 38]]⟩,
  ⟨[(1, 3)], 1, [30, 31], [[30, 31, 39]]⟩,
  ⟨[(3, 4)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[(2, 4)], 2, [25, 26], [[26, 27, 35], [25, 27, 29]]⟩,
  ⟨[(3, 5)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(0, 4)], 2, [0, 4], [[0, 2, 5], [4, 5, 43]]⟩,
  ⟨[(3, 5)], 1, [22, 24], [[22, 24, 26]]⟩,
  ⟨[], 1, [23, 32], [[23, 24, 32]]⟩,
  ⟨[(1, 6)], 2, [34, 42], [[32, 34, 37], [36, 37, 42]]⟩,
  ⟨[(3, 7)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(3, 7)], 2, [7, 41], [[40, 41, 42], [7, 8, 40]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 41]]⟩,
  ⟨[], 1, [11, 16], [[11, 13, 16]]⟩,
  ⟨[(6, 9)], 2, [15, 33], [[33, 34, 44], [15, 16, 44]]⟩,
  ⟨[(1, 9)], 2, [19, 21], [[19, 20, 23], [20, 21, 33]]⟩,
  ⟨[(7, 9), (8, 10)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(1, 9), (8, 10)], 2, [14, 17], [[17, 18, 21], [14, 15, 18]]⟩,
  ⟨[(0, 4), (1, 3), (2, 3), (3, 8), (4, 6), (5, 9), (6, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1198665, 17451593, 139086409, 137, 17, 35401, 8777, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [17], [], [], [12], [], [3], [], [2, 3], [], [], [], [8], [], [1], [], [], [0, 1], [], [4], [], [], [16], [], [], [21], [21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25], [4, 15], [0, 1, 5], [0, 1, 5, 6, 7, 8], [16, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 4, 5, 6, 7, 8, 13, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 24, 25], [11, 12], [2, 3, 9], [2, 3, 9, 10, 11, 12], [17, 18], [7, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0332


open D0332
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0332
namespace Bench.D0333
namespace D0333
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 16), (2, 17), (3, 4), (3, 17), (4, 5), (4, 13), (4, 17), (5, 6), (5, 13), (5, 15), (6, 7), (6, 15), (7, 8), (7, 14), (7, 15), (8, 9), (8, 14), (9, 10), (9, 12), (9, 14), (10, 11), (10, 12), (10, 19), (11, 18), (11, 19), (12, 14), (12, 15), (12, 19), (13, 15), (13, 16), (13, 17), (13, 18), (13, 19), (14, 15), (15, 19), (16, 17), (16, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 39, 44], [[38, 39, 44]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 44]]⟩,
  ⟨[], 1, [27, 29], [[27, 29, 31]]⟩,
  ⟨[(1, 4)], 1, [35, 41], [[35, 39, 41]]⟩,
  ⟨[(1, 4)], 2, [28, 33], [[28, 29, 34], [33, 34, 41]]⟩,
  ⟨[(2, 5)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 5)], 2, [4, 36], [[36, 38, 43], [4, 5, 43]]⟩,
  ⟨[(2, 6)], 1, [32, 40], [[32, 33, 40]]⟩,
  ⟨[(4, 7)], 2, [24, 26], [[25, 26, 32], [24, 25, 28]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[(4, 7)], 2, [19, 21], [[19, 20, 23], [20, 21, 40]]⟩,
  ⟨[(5, 8)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(2, 8)], 2, [8, 37], [[7, 8, 42], [36, 37, 42]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 37]]⟩,
  ⟨[(1, 10)], 2, [11, 16], [[15, 16, 35], [11, 12, 15]]⟩,
  ⟨[(1, 9), (8, 10)], 2, [6, 9], [[9, 10, 13], [6, 8, 10]]⟩,
  ⟨[(5, 9), (8, 10)], 2, [14, 17], [[14, 16, 18], [17, 18, 21]]⟩,
  ⟨[(1, 2), (2, 5), (3, 8), (4, 5), (5, 9), (6, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[38423113, 4681, 1198665, 68169, 17, 265, 4, 558516809],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [18], [], [9], [], [], [3], [], [], [2, 3], [], [5], [], [], [0], [], [], [0, 1], [], [10], [], [], [10, 12], [], [14], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25], [23], [10, 12, 13], [0, 1, 10, 11, 12, 13, 15], [14, 20], [4, 5], [2, 3, 6, 7, 8, 9], [2, 3, 6], [2, 3, 6, 7, 8, 9, 16, 17, 18], [0, 1, 4, 5, 10, 11, 12, 13, 14, 15, 20, 21, 22], [0, 1, 11], [0, 1, 10, 11, 12, 13, 14, 15, 20, 21], [7, 9], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0333


open D0333
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0333
namespace Bench.D0336
namespace D0336
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 18), (3, 4), (3, 17), (3, 18), (4, 5), (4, 17), (5, 6), (5, 15), (5, 17), (6, 7), (6, 15), (6, 16), (7, 8), (7, 16), (8, 9), (8, 12), (8, 14), (8, 16), (9, 10), (9, 14), (10, 11), (10, 13), (10, 14), (11, 13), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 18), (12, 19), (13, 14), (13, 19), (15, 16), (15, 17), (15, 18), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [28, 29, 38], [[28, 29, 38]]⟩,
  ⟨[(0, 2)], 1, [27, 30], [[27, 28, 30]]⟩,
  ⟨[], 1, [31, 39], [[30, 31, 39]]⟩,
  ⟨[(0, 3)], 2, [33, 37], [[32, 37, 39], [32, 33, 38]]⟩,
  ⟨[], 1, [36, 44], [[36, 37, 44]]⟩,
  ⟨[(4, 5)], 1, [34, 42], [[34, 36, 42]]⟩,
  ⟨[(5, 6)], 1, [35, 40], [[34, 35, 40]]⟩,
  ⟨[(3, 7)], 2, [23, 24], [[22, 23, 33], [22, 24, 35]]⟩,
  ⟨[(1, 7)], 2, [21, 25], [[25, 26, 29], [21, 23, 26]]⟩,
  ⟨[(1, 7)], 1, [19, 20], [[19, 20, 24]]⟩,
  ⟨[(3, 7)], 2, [16, 17], [[16, 18, 20], [17, 18, 40]]⟩,
  ⟨[(0, 8)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(4, 7)], 2, [0, 4], [[0, 2, 5], [4, 5, 44]]⟩,
  ⟨[], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(5, 9)], 2, [9, 41], [[9, 10, 43], [41, 42, 43]]⟩,
  ⟨[(0, 9)], 2, [13, 15], [[14, 15, 41], [13, 14, 17]]⟩,
  ⟨[(0, 9)], 2, [8, 11], [[8, 9, 12], [11, 12, 15]]⟩,
  ⟨[(0, 7), (1, 8), (2, 5), (3, 9), (4, 10), (5, 7), (6, 10), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4794697, 304687433, 8989001, 18761, 272713, 585, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [8], [], [7], [], [], [6, 7], [], [0], [], [], [0, 1], [], [3], [], [], [11], [], [], [], [11, 13], [], [15], [], [], [14, 15], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [14, 15, 16, 22, 25], [16], [3, 11, 12, 13, 17, 18], [11, 13, 17], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 17, 18, 19, 20], [14, 15, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25], [3, 12], [0, 1, 2], [0, 1, 2, 4, 5, 6, 7], [4, 6, 7], [8, 9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0336


open D0336
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0336
namespace Bench.D0337
namespace D0337
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 16), (2, 18), (3, 4), (3, 16), (4, 5), (4, 14), (4, 16), (5, 6), (5, 14), (5, 15), (6, 7), (6, 15), (7, 8), (7, 13), (7, 15), (8, 9), (8, 12), (8, 13), (9, 10), (9, 12), (10, 11), (10, 12), (10, 17), (11, 17), (11, 19), (12, 13), (12, 14), (12, 17), (13, 14), (13, 15), (14, 15), (14, 16), (14, 17), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 44], [[4, 5, 44]]⟩,
  ⟨[(0, 2)], 2, [30, 42], [[30, 31, 43], [42, 43, 44]]⟩,
  ⟨[(0, 3)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(0, 3)], 2, [7, 40], [[7, 8, 41], [40, 41, 42]]⟩,
  ⟨[(2, 4)], 1, [27, 29], [[27, 29, 30]]⟩,
  ⟨[], 1, [28, 34], [[28, 29, 34]]⟩,
  ⟨[(2, 5)], 2, [33, 38], [[33, 34, 39], [38, 39, 40]]⟩,
  ⟨[(3, 6)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(3, 6)], 2, [9, 12], [[9, 10, 13], [12, 13, 38]]⟩,
  ⟨[], 1, [11, 15], [[11, 12, 15]]⟩,
  ⟨[(5, 8)], 1, [32, 35], [[32, 33, 35]]⟩,
  ⟨[(5, 8)], 2, [16, 36], [[35, 36, 37], [15, 16, 37]]⟩,
  ⟨[(2, 9)], 1, [25, 26], [[25, 26, 28]]⟩,
  ⟨[(5, 9)], 2, [22, 24], [[23, 24, 32], [22, 23, 26]]⟩,
  ⟨[(2, 9)], 2, [19, 21], [[19, 20, 24], [20, 21, 36]]⟩,
  ⟨[(8, 9)], 2, [14, 17], [[14, 16, 18], [17, 18, 21]]⟩,
  ⟨[(0, 1), (2, 3), (3, 6), (4, 7), (5, 9), (6, 10), (7, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9062985, 1198665, 4681, 68169, 137, 575294025, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [24], [], [], [20], [], [13], [], [], [11, 13], [], [10], [], [], [0], [], [], [0, 1], [], [], [2], [], [5], [], [5, 6], [], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [2, 4], [0, 1, 2, 3, 4, 7, 8, 9, 10], [5, 6, 16], [0, 1, 3, 7, 8, 10], [0, 1, 3], [8, 10], [11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [18, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24], [23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0337


open D0337
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0337
namespace Bench.D0338
namespace D0338
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 17), (1, 18), (2, 3), (2, 18), (3, 4), (3, 14), (3, 16), (3, 18), (4, 5), (4, 14), (5, 6), (5, 12), (5, 14), (6, 7), (6, 12), (6, 15), (7, 8), (7, 15), (8, 9), (8, 15), (8, 19), (9, 10), (9, 19), (10, 11), (10, 13), (10, 19), (11, 13), (11, 17), (12, 14), (12, 15), (12, 16), (13, 15), (13, 16), (13, 17), (13, 19), (14, 16), (15, 16), (15, 19), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 40], [[33, 34, 40]]⟩,
  ⟨[(1, 2)], 1, [32, 39], [[32, 34, 39]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 39]]⟩,
  ⟨[], 1, [11, 43], [[10, 11, 43]]⟩,
  ⟨[], 1, [42, 44], [[42, 43, 44]]⟩,
  ⟨[(1, 6)], 2, [35, 37], [[36, 37, 42], [35, 36, 40]]⟩,
  ⟨[(1, 6)], 1, [4, 5], [[4, 5, 44]]⟩,
  ⟨[(4, 6)], 2, [3, 6], [[3, 5, 7], [6, 7, 11]]⟩,
  ⟨[(1, 7)], 1, [30, 31], [[30, 31, 37]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(4, 7)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(2, 7)], 1, [15, 16], [[15, 16, 32]]⟩,
  ⟨[(0, 8)], 2, [14, 19], [[18, 19, 33], [14, 15, 18]]⟩,
  ⟨[(4, 8)], 1, [27, 28], [[27, 28, 30]]⟩,
  ⟨[(5, 8)], 2, [29, 41], [[28, 29, 38], [35, 38, 41]]⟩,
  ⟨[(0, 8), (3, 9)], 2, [8, 12], [[12, 13, 16], [8, 9, 13]]⟩,
  ⟨[(3, 9)], 1, [23, 24], [[23, 24, 41]]⟩,
  ⟨[(0, 9)], 2, [22, 25], [[22, 24, 26], [25, 26, 29]]⟩,
  ⟨[(0, 9), (4, 10)], 2, [17, 20], [[17, 19, 21], [20, 21, 23]]⟩,
  ⟨[(0, 2), (1, 6), (2, 6), (3, 8), (4, 8), (5, 7), (6, 9), (7, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37193, 307384649, 585, 545097, 1097, 4, 33, 17977673],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [13], [], [], [16], [], [], [], [16, 17], [], [6], [], [], [5, 6], [], [11], [], [], [0], [], [0, 1], [], [], [2], [], [], [2, 3], [9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [5, 6, 12], [10, 11], [5, 6, 12, 23, 24], [0, 1, 2, 3, 4, 7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 20, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [2, 3, 7], [23], [5, 6, 10, 11, 12, 23, 24, 25], [0, 1, 4], [13, 16, 17, 18, 21, 22], [16, 17, 22], [13, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0338


open D0338
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0338
namespace Bench.D0340
namespace D0340
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 13), (1, 14), (1, 19), (2, 3), (2, 14), (3, 4), (3, 12), (3, 14), (4, 5), (4, 12), (4, 17), (5, 6), (5, 17), (6, 7), (6, 16), (6, 17), (7, 8), (7, 16), (7, 18), (8, 9), (8, 18), (9, 10), (9, 15), (9, 18), (10, 11), (10, 15), (11, 15), (11, 19), (12, 13), (12, 14), (12, 16), (12, 17), (12, 18), (13, 14), (13, 15), (13, 18), (13, 19), (15, 18), (15, 19), (16, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[], 1, [4, 40], [[4, 6, 40]]⟩,
  ⟨[(0, 2)], 2, [30, 38], [[30, 31, 42], [38, 40, 42]]⟩,
  ⟨[(0, 3)], 1, [5, 37], [[4, 5, 37]]⟩,
  ⟨[(3, 4)], 1, [3, 8], [[3, 5, 8]]⟩,
  ⟨[], 1, [7, 11], [[7, 8, 11]]⟩,
  ⟨[(3, 5)], 2, [10, 32], [[10, 11, 33], [32, 33, 37]]⟩,
  ⟨[(0, 5)], 2, [36, 41], [[32, 36, 39], [38, 39, 41]]⟩,
  ⟨[(0, 6)], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[(5, 7)], 1, [34, 44], [[34, 36, 44]]⟩,
  ⟨[(5, 8)], 2, [14, 43], [[34, 35, 43], [13, 14, 35]]⟩,
  ⟨[(0, 8)], 1, [26, 27], [[26, 27, 41]]⟩,
  ⟨[(2, 9)], 2, [25, 28], [[25, 26, 29], [28, 29, 30]]⟩,
  ⟨[(5, 9)], 1, [21, 22], [[21, 22, 44]]⟩,
  ⟨[(0, 10)], 2, [17, 19], [[17, 18, 21], [18, 19, 43]]⟩,
  ⟨[(7, 9)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(0, 9), (2, 10)], 2, [20, 23], [[23, 24, 27], [20, 22, 24]]⟩,
  ⟨[(0, 1), (1, 4), (2, 3), (3, 6), (5, 6), (6, 7), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1161, 17, 33, 76714633, 299657, 17033, 4362889, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [], [24], [], [19], [], [], [18, 19], [], [13], [], [], [2], [], [], [2, 3], [], [4], [], [], [1], [], [], [0, 1], [], [7], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [16, 17, 18, 19, 20], [16, 18, 19], [2, 3, 5, 10, 11, 13], [11, 13], [2, 3, 4, 5, 6, 10, 11, 12, 13], [20], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20], [23, 24], [0, 1, 9], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24], [2, 3, 5], [4, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0340


open D0340
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0340
namespace Bench.D0342
namespace D0342
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 12), (1, 18), (2, 3), (2, 12), (3, 4), (3, 12), (3, 19), (4, 5), (4, 17), (4, 19), (5, 6), (5, 13), (5, 17), (6, 7), (6, 13), (7, 8), (7, 13), (7, 14), (8, 9), (8, 14), (9, 10), (9, 14), (9, 15), (10, 11), (10, 15), (10, 16), (11, 16), (11, 18), (12, 18), (12, 19), (13, 14), (13, 15), (13, 17), (14, 15), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 41], [[30, 31, 41]]⟩,
  ⟨[], 1, [40, 42], [[40, 41, 42]]⟩,
  ⟨[], 1, [43, 44], [[42, 43, 44]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 44]]⟩,
  ⟨[(0, 5)], 2, [0, 4], [[0, 2, 5], [4, 5, 32]]⟩,
  ⟨[(1, 5)], 1, [27, 29], [[27, 29, 30]]⟩,
  ⟨[(2, 5)], 2, [28, 39], [[28, 29, 38], [38, 39, 40]]⟩,
  ⟨[(3, 6)], 1, [12, 13], [[12, 13, 43]]⟩,
  ⟨[(0, 6)], 2, [8, 9], [[9, 10, 33], [8, 10, 13]]⟩,
  ⟨[(0, 7)], 1, [11, 16], [[11, 12, 16]]⟩,
  ⟨[(3, 7)], 2, [15, 35], [[35, 36, 39], [15, 16, 36]]⟩,
  ⟨[], 1, [34, 37], [[34, 35, 37]]⟩,
  ⟨[(5, 8)], 2, [24, 25], [[24, 26, 28], [25, 26, 37]]⟩,
  ⟨[(0, 8), (1, 9)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(5, 9)], 1, [20, 21], [[20, 21, 34]]⟩,
  ⟨[(7, 10)], 2, [14, 17], [[14, 15, 18], [17, 18, 20]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [19, 22], [[22, 23, 25], [19, 21, 23]]⟩,
  ⟨[(0, 4), (1, 8), (2, 5), (3, 6), (4, 6), (5, 8), (6, 7), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 35145, 2246985, 71977289, 558516553, 4425, 4, 1097],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [19], [], [6], [], [5, 6], [], [], [], [14], [], [], [12], [], [2], [], [2, 3], [], [], [1], [], [0, 1], [], [], [7], [], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [19, 20], [5, 6, 13], [2, 3, 4], [0, 1, 2, 3, 4, 8, 9], [11, 12], [0, 1, 8], [7, 16], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23], [5, 6, 13, 14, 15, 19, 20, 21, 22], [14, 15], [5, 6, 13, 19, 20, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0342


open D0342
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0342
namespace Bench.D0347
namespace D0347
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 14), (1, 19), (2, 3), (2, 14), (2, 15), (3, 4), (3, 12), (3, 15), (4, 5), (4, 12), (5, 6), (5, 12), (5, 17), (6, 7), (6, 17), (7, 8), (7, 13), (7, 16), (7, 17), (8, 9), (8, 16), (9, 10), (9, 16), (9, 18), (10, 11), (10, 18), (11, 18), (11, 19), (12, 13), (12, 15), (12, 17), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (14, 15), (14, 18), (14, 19), (16, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [7, 8, 40], [[7, 8, 40]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 40]]⟩,
  ⟨[(2, 3)], 1, [39, 41], [[35, 39, 41]]⟩,
  ⟨[], 1, [42, 44], [[41, 42, 44]]⟩,
  ⟨[(0, 5)], 2, [3, 5], [[4, 5, 42], [3, 4, 7]]⟩,
  ⟨[(0, 5)], 1, [30, 31], [[30, 31, 44]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(0, 5)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(0, 5)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[], 1, [25, 27], [[25, 27, 29]]⟩,
  ⟨[(3, 6)], 2, [26, 37], [[26, 27, 43], [37, 39, 43]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 37]]⟩,
  ⟨[(6, 7)], 2, [19, 23], [[19, 21, 24], [23, 24, 26]]⟩,
  ⟨[(2, 8)], 1, [32, 33], [[32, 33, 36]]⟩,
  ⟨[(6, 9)], 2, [22, 34], [[20, 22, 38], [32, 34, 38]]⟩,
  ⟨[(1, 8), (6, 9)], 2, [6, 10], [[6, 8, 11], [10, 11, 33]]⟩,
  ⟨[(6, 9)], 1, [15, 16], [[15, 16, 34]]⟩,
  ⟨[(1, 9)], 2, [14, 17], [[14, 16, 18], [17, 18, 22]]⟩,
  ⟨[(1, 9), (6, 10)], 2, [9, 12], [[12, 13, 15], [9, 10, 13]]⟩,
  ⟨[(1, 4), (2, 8), (3, 9), (4, 10), (5, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1097, 1200713, 17, 265, 2249289, 70217, 143282761, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [17], [], [21], [], [], [], [5], [], [1], [], [0, 1], [], [], [2], [], [], [], [2, 3], [], [10], [], [10, 11], [], [], [15], [15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 7, 8], [5, 6], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 21, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [12], [2, 3, 7], [10, 11, 12, 13, 14], [21, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 21, 23, 24, 25], [17, 20], [10, 11, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 20, 21, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0347


open D0347
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0347
noncomputable def D0332seed1_0 := weave 18 Bench.D0332.init Bench.D0333.init
noncomputable def D0332seed1_1 := weave 18 Bench.D0336.init Bench.D0337.init
noncomputable def D0332seed1_2 := weave 18 Bench.D0338.init Bench.D0340.init
noncomputable def D0332seed1_3 := weave 18 Bench.D0342.init Bench.D0347.init
noncomputable def D0332seed2_0 := weave 19 D0332seed1_0 D0332seed1_1
noncomputable def D0332seed2_1 := weave 19 D0332seed1_2 D0332seed1_3
noncomputable def D0332seed3_0 := weave 20 D0332seed2_0 D0332seed2_1
theorem D0332v0 : Verified Wide12x3.dims Wide12x3.wires D0332seed3_0 0 D0332seed3_0 := start _ _ _
theorem D0332ck11 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 11 D0332seed3_0 = true := by decide +kernel
theorem D0332v11 : Verified Wide12x3.dims Wide12x3.wires D0332seed3_0 11 (validMask Wide12x3.dims) := chunk_verified (n:=11) Wide12x3.good Wide12x3.perm D0332v0 D0332ck11
theorem D0332split3_0 : Full Wide12x2.dims Wide12x2.wires D0332seed2_0 11 ∧ Full Wide12x2.dims Wide12x2.wires D0332seed2_1 11 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0332v11
theorem D0332split2_0 : Full Wide12x1.dims Wide12x1.wires D0332seed1_0 11 ∧ Full Wide12x1.dims Wide12x1.wires D0332seed1_1 11 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0332split3_0.1
theorem D0332split2_1 : Full Wide12x1.dims Wide12x1.wires D0332seed1_2 11 ∧ Full Wide12x1.dims Wide12x1.wires D0332seed1_3 11 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0332split3_0.2
theorem D0332split1_0 : Full gs net Bench.D0332.init 11 ∧ Full gs net Bench.D0333.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0332split2_0.1
theorem D0332split1_1 : Full gs net Bench.D0336.init 11 ∧ Full gs net Bench.D0337.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0332split2_0.2
theorem D0332split1_2 : Full gs net Bench.D0338.init 11 ∧ Full gs net Bench.D0340.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0332split2_1.1
theorem D0332split1_3 : Full gs net Bench.D0342.init 11 ∧ Full gs net Bench.D0347.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0332split2_1.2
theorem Bench.D0332.result : Certified Bench.D0332.D0332.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0332.program_ok routing D0332split1_0.1
#print axioms Bench.D0332.result
theorem Bench.D0333.result : Certified Bench.D0333.D0333.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0333.program_ok routing D0332split1_0.2
#print axioms Bench.D0333.result
theorem Bench.D0336.result : Certified Bench.D0336.D0336.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0336.program_ok routing D0332split1_1.1
#print axioms Bench.D0336.result
theorem Bench.D0337.result : Certified Bench.D0337.D0337.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0337.program_ok routing D0332split1_1.2
#print axioms Bench.D0337.result
theorem Bench.D0338.result : Certified Bench.D0338.D0338.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0338.program_ok routing D0332split1_2.1
#print axioms Bench.D0338.result
theorem Bench.D0340.result : Certified Bench.D0340.D0340.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0340.program_ok routing D0332split1_2.2
#print axioms Bench.D0340.result
theorem Bench.D0342.result : Certified Bench.D0342.D0342.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0342.program_ok routing D0332split1_3.1
#print axioms Bench.D0342.result
theorem Bench.D0347.result : Certified Bench.D0347.D0347.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0347.program_ok routing D0332split1_3.2
#print axioms Bench.D0347.result
