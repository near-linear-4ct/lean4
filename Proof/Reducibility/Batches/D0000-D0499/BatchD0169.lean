import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0169
namespace D0169
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 16), (2, 18), (3, 4), (3, 16), (4, 5), (4, 14), (4, 16), (5, 6), (5, 14), (6, 7), (6, 12), (6, 14), (6, 15), (7, 8), (7, 12), (8, 9), (8, 12), (8, 13), (9, 10), (9, 13), (10, 11), (10, 13), (10, 17), (11, 17), (11, 19), (12, 13), (12, 15), (12, 17), (13, 17), (14, 15), (14, 16), (15, 16), (15, 17), (15, 18), (16, 18), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 44], [[4, 5, 44]]⟩,
  ⟨[(0, 2)], 2, [30, 42], [[42, 43, 44], [30, 31, 43]]⟩,
  ⟨[], 1, [39, 40], [[39, 40, 42]]⟩,
  ⟨[(0, 4)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(0, 4)], 2, [7, 38], [[7, 8, 41], [38, 40, 41]]⟩,
  ⟨[(2, 5)], 1, [27, 29], [[27, 29, 30]]⟩,
  ⟨[], 1, [28, 35], [[28, 29, 35]]⟩,
  ⟨[(3, 6)], 2, [32, 33], [[33, 34, 39], [32, 34, 35]]⟩,
  ⟨[(4, 7)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[(2, 8)], 2, [12, 36], [[12, 13, 37], [36, 37, 38]]⟩,
  ⟨[(4, 8)], 2, [17, 18], [[17, 19, 33], [18, 19, 36]]⟩,
  ⟨[(4, 8)], 2, [11, 14], [[11, 12, 15], [14, 15, 18]]⟩,
  ⟨[(4, 9)], 1, [16, 21], [[16, 17, 21]]⟩,
  ⟨[(6, 9)], 2, [20, 24], [[20, 21, 23], [23, 24, 32]]⟩,
  ⟨[(3, 9)], 2, [22, 25], [[22, 24, 26], [25, 26, 28]]⟩,
  ⟨[(0, 1), (2, 7), (3, 7), (4, 8), (5, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[150089, 17910345, 4681, 543305, 137, 575752777, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [24], [], [], [19], [], [12], [], [], [11, 12], [], [5], [], [], [5, 6], [], [], [4], [], [2, 4], [], [], [0], [], [0, 1], [], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [2, 3, 4], [7], [0, 1, 2, 3, 4, 14, 15], [0, 1, 15], [5, 6, 8], [9, 11, 12], [5, 6, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 7, 13, 14, 15], [5, 6, 8, 9, 10, 11, 12, 17, 18, 19], [17, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24], [23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0169


open D0169
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0169
namespace Bench.D0170
namespace D0170
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 17), (1, 18), (2, 3), (2, 18), (3, 4), (3, 13), (3, 18), (4, 5), (4, 12), (4, 13), (5, 6), (5, 12), (6, 7), (6, 12), (6, 15), (7, 8), (7, 15), (8, 9), (8, 14), (8, 15), (8, 16), (9, 10), (9, 16), (10, 11), (10, 16), (10, 19), (11, 17), (11, 19), (12, 13), (12, 14), (12, 15), (13, 14), (13, 17), (13, 18), (13, 19), (14, 15), (14, 16), (14, 19), (16, 19), (17, 18), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 37, 43], [[36, 37, 43]]⟩,
  ⟨[(1, 2)], 1, [9, 10], [[9, 10, 37]]⟩,
  ⟨[(1, 3)], 1, [4, 5], [[4, 5, 43]]⟩,
  ⟨[(1, 3)], 2, [3, 6], [[6, 7, 10], [3, 5, 7]]⟩,
  ⟨[(0, 4)], 1, [38, 44], [[36, 38, 44]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 44]]⟩,
  ⟨[(5, 6)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(1, 5)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(2, 5)], 1, [8, 13], [[8, 9, 13]]⟩,
  ⟨[(4, 6)], 1, [35, 41], [[35, 38, 41]]⟩,
  ⟨[(4, 7)], 2, [12, 33], [[12, 13, 32], [32, 33, 35]]⟩,
  ⟨[(4, 7)], 1, [40, 42], [[40, 41, 42]]⟩,
  ⟨[(1, 7)], 2, [27, 28], [[27, 29, 31], [28, 29, 42]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 28]]⟩,
  ⟨[(1, 8)], 2, [21, 22], [[21, 24, 26], [22, 24, 40]]⟩,
  ⟨[(4, 8)], 2, [23, 34], [[22, 23, 39], [33, 34, 39]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 34]]⟩,
  ⟨[(8, 9)], 2, [16, 19], [[16, 18, 20], [19, 20, 23]]⟩,
  ⟨[(6, 9), (8, 10)], 2, [11, 14], [[11, 12, 15], [14, 15, 17]]⟩,
  ⟨[(0, 2), (1, 3), (3, 5), (4, 9), (5, 10), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4425, 585, 4802889, 280905, 17385801, 4, 33, 573131081],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [17], [], [], [22], [], [], [21, 22], [], [], [16], [], [0], [], [0, 1], [], [], [2], [], [], [2, 3], [], [], [7], [], [7, 9], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25], [10], [13, 16], [0, 1, 2, 3, 4, 5, 6], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 13, 14, 16], [17, 21, 22, 23, 24, 25], [21, 22, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16], [2, 3, 5], [8], [7, 8, 9, 11, 12], [7, 9, 11], [17, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0170


open D0170
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0170
namespace Bench.D0171
namespace D0171
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 13), (1, 15), (1, 19), (2, 3), (2, 13), (3, 4), (3, 13), (3, 14), (4, 5), (4, 14), (5, 6), (5, 12), (5, 14), (6, 7), (6, 12), (6, 18), (7, 8), (7, 18), (8, 9), (8, 17), (8, 18), (9, 10), (9, 16), (9, 17), (10, 11), (10, 16), (11, 16), (11, 19), (12, 13), (12, 14), (12, 15), (12, 18), (13, 14), (13, 15), (15, 16), (15, 17), (15, 18), (15, 19), (16, 17), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [23, 24, 44], [[23, 24, 44]]⟩,
  ⟨[(0, 2)], 1, [22, 27], [[22, 23, 27]]⟩,
  ⟨[], 1, [26, 42], [[26, 27, 42]]⟩,
  ⟨[(0, 3)], 2, [38, 40], [[38, 39, 42], [39, 40, 44]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 40]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 35]]⟩,
  ⟨[(1, 5)], 2, [17, 20], [[17, 19, 21], [20, 21, 24]]⟩,
  ⟨[(3, 6)], 1, [41, 43], [[38, 41, 43]]⟩,
  ⟨[(6, 7)], 1, [5, 6], [[5, 6, 41]]⟩,
  ⟨[(4, 8)], 2, [4, 32], [[4, 5, 37], [32, 34, 37]]⟩,
  ⟨[(6, 8)], 1, [30, 31], [[30, 31, 43]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(4, 8)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(0, 7), (4, 8)], 2, [25, 28], [[28, 29, 30], [25, 26, 29]]⟩,
  ⟨[(1, 8)], 1, [14, 15], [[14, 15, 18]]⟩,
  ⟨[(6, 8)], 2, [16, 36], [[15, 16, 33], [32, 33, 36]]⟩,
  ⟨[(8, 9)], 1, [12, 13], [[12, 13, 16]]⟩,
  ⟨[(8, 9)], 2, [9, 10], [[10, 11, 36], [9, 11, 13]]⟩,
  ⟨[(0, 9)], 2, [3, 7], [[7, 8, 10], [3, 4, 8]]⟩,
  ⟨[(0, 4), (1, 9), (2, 10), (3, 4), (4, 8), (5, 6), (7, 8), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37513, 17, 2185, 33, 72503945, 9589385, 545417, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [], [10], [], [1], [], [0, 1], [], [], [3], [], [], [3, 4], [], [7], [], [], [17], [], [], [17, 18], [], [], [24], [], [9], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6], [3, 4, 5], [0, 1, 2, 3, 4, 5, 6, 13, 14], [7, 19], [0, 1, 2], [13], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 17, 18, 19, 20, 22, 25], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 19, 20], [10, 15], [23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [17, 18, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0171


open D0171
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0171
namespace Bench.D0174
namespace D0174
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 12), (1, 19), (2, 3), (2, 12), (2, 15), (3, 4), (3, 13), (3, 15), (4, 5), (4, 13), (5, 6), (5, 13), (5, 17), (6, 7), (6, 17), (7, 8), (7, 14), (7, 16), (7, 17), (8, 9), (8, 16), (9, 10), (9, 16), (9, 18), (10, 11), (10, 18), (11, 18), (11, 19), (12, 14), (12, 15), (12, 16), (12, 18), (12, 19), (13, 14), (13, 15), (13, 17), (14, 15), (14, 16), (14, 17), (16, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 36], [[4, 5, 36]]⟩,
  ⟨[(0, 2)], 2, [30, 35], [[30, 31, 44], [35, 36, 44]]⟩,
  ⟨[], 1, [34, 43], [[34, 35, 43]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 43]]⟩,
  ⟨[(4, 5)], 1, [23, 24], [[23, 24, 26]]⟩,
  ⟨[], 1, [19, 21], [[19, 21, 24]]⟩,
  ⟨[(3, 6)], 2, [20, 32], [[32, 34, 41], [20, 21, 41]]⟩,
  ⟨[(2, 6), (4, 7)], 2, [25, 28], [[28, 29, 30], [25, 27, 29]]⟩,
  ⟨[(0, 7)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(4, 7)], 2, [8, 40], [[32, 33, 40], [7, 8, 33]]⟩,
  ⟨[], 1, [37, 38], [[37, 38, 40]]⟩,
  ⟨[(2, 9)], 2, [22, 39], [[37, 39, 42], [20, 22, 42]]⟩,
  ⟨[(2, 8), (7, 9)], 2, [6, 10], [[6, 8, 11], [10, 11, 38]]⟩,
  ⟨[(7, 9)], 1, [15, 16], [[15, 16, 39]]⟩,
  ⟨[(7, 10)], 2, [9, 12], [[9, 10, 13], [12, 13, 15]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [14, 17], [[17, 18, 22], [14, 16, 18]]⟩,
  ⟨[(0, 1), (1, 4), (2, 8), (3, 8), (4, 7), (5, 9), (6, 10), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 1097, 1200713, 265, 2249289, 70217, 143282761, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [24], [], [12], [], [], [], [5], [], [2], [], [2, 3], [], [], [1], [], [], [], [0, 1], [], [17], [], [17, 18], [], [], [14], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20], [23, 24], [0, 1, 2, 3, 4, 7, 8], [5, 6], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [16], [0, 1, 8], [17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0174


open D0174
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0174
namespace Bench.D0320
namespace D0320
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 12), (1, 14), (1, 19), (2, 3), (2, 14), (3, 4), (3, 14), (3, 17), (4, 5), (4, 17), (5, 6), (5, 17), (5, 18), (6, 7), (6, 18), (7, 8), (7, 13), (7, 15), (7, 18), (8, 9), (8, 13), (9, 10), (9, 13), (9, 16), (10, 11), (10, 16), (11, 16), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 19), (13, 15), (13, 16), (14, 17), (15, 17), (15, 18), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[(0, 2)], 1, [30, 43], [[30, 31, 43]]⟩,
  ⟨[(0, 2)], 2, [4, 35], [[35, 37, 43], [4, 6, 37]]⟩,
  ⟨[], 1, [32, 39], [[32, 35, 39]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 39]]⟩,
  ⟨[(4, 5)], 1, [23, 24], [[23, 24, 26]]⟩,
  ⟨[(3, 6)], 1, [34, 38], [[32, 34, 38]]⟩,
  ⟨[(3, 6)], 2, [19, 21], [[19, 20, 24], [20, 21, 38]]⟩,
  ⟨[], 1, [22, 42], [[21, 22, 42]]⟩,
  ⟨[(3, 7)], 2, [36, 44], [[41, 42, 44], [34, 36, 41]]⟩,
  ⟨[(2, 8)], 2, [5, 40], [[4, 5, 33], [33, 36, 40]]⟩,
  ⟨[(0, 7), (4, 8)], 2, [25, 28], [[25, 27, 29], [28, 29, 30]]⟩,
  ⟨[(4, 8)], 1, [10, 11], [[10, 11, 40]]⟩,
  ⟨[(0, 9)], 2, [3, 7], [[7, 8, 10], [3, 5, 8]]⟩,
  ⟨[(3, 9)], 1, [17, 18], [[17, 18, 22]]⟩,
  ⟨[(2, 9)], 2, [14, 15], [[14, 16, 18], [15, 16, 44]]⟩,
  ⟨[(0, 9)], 2, [9, 12], [[12, 13, 15], [9, 11, 13]]⟩,
  ⟨[(0, 1), (1, 8), (2, 3), (3, 9), (4, 10), (5, 8), (6, 9), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 1200777, 33, 2249353, 143282825, 2185, 70281, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [], [24], [], [6], [], [5, 6], [], [], [1], [], [0, 1], [], [], [2], [], [], [], [2, 4], [], [15], [], [15, 18], [], [], [8], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16, 17], [10], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [5, 6, 7, 10, 11], [22, 24], [16], [15, 18, 19], [5, 6, 7], [0, 1, 2, 3, 4, 12, 14], [2, 4, 14], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24], [0, 1, 3]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0320


open D0320
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0320
namespace Bench.D0322
namespace D0322
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 13), (1, 14), (1, 19), (2, 3), (2, 13), (3, 4), (3, 13), (3, 16), (4, 5), (4, 16), (5, 6), (5, 12), (5, 16), (6, 7), (6, 12), (6, 17), (7, 8), (7, 17), (8, 9), (8, 17), (8, 18), (9, 10), (9, 15), (9, 18), (10, 11), (10, 15), (11, 15), (11, 19), (12, 13), (12, 16), (12, 17), (12, 18), (13, 14), (13, 16), (13, 18), (14, 15), (14, 18), (14, 19), (15, 18), (15, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 43], [[30, 31, 43]]⟩,
  ⟨[(0, 2)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[(0, 2)], 2, [5, 39], [[39, 41, 43], [5, 6, 41]]⟩,
  ⟨[], 1, [40, 42], [[39, 40, 42]]⟩,
  ⟨[(2, 4)], 2, [4, 38], [[36, 38, 40], [4, 5, 36]]⟩,
  ⟨[(1, 4)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[(2, 4)], 2, [25, 27], [[26, 27, 42], [25, 26, 29]]⟩,
  ⟨[(1, 5)], 1, [32, 35], [[32, 35, 38]]⟩,
  ⟨[], 1, [34, 44], [[34, 35, 44]]⟩,
  ⟨[(1, 6)], 2, [22, 23], [[22, 24, 27], [23, 24, 44]]⟩,
  ⟨[(3, 7)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[], 1, [7, 10], [[7, 8, 10]]⟩,
  ⟨[(5, 8)], 2, [11, 33], [[10, 11, 37], [32, 33, 37]]⟩,
  ⟨[(3, 9)], 1, [20, 21], [[20, 21, 23]]⟩,
  ⟨[(1, 9)], 2, [17, 18], [[17, 19, 21], [18, 19, 34]]⟩,
  ⟨[(3, 9)], 2, [14, 16], [[14, 15, 18], [15, 16, 33]]⟩,
  ⟨[(8, 9)], 2, [9, 12], [[12, 13, 16], [9, 11, 13]]⟩,
  ⟨[(1, 7), (2, 5), (3, 9), (4, 10), (5, 8), (6, 9), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37513, 17, 33, 72503945, 2185, 545417, 17977993, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [], [23], [], [10], [], [9, 10], [], [], [1], [], [], [0, 1], [], [2], [], [], [4], [], [4, 6], [], [], [], [11], [], [16], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 3, 7, 8, 9, 10], [0, 1, 3], [2, 5], [2, 4, 5, 6, 12, 13], [19], [7, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 18, 19], [22, 23], [11, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23], [4, 6, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0322


open D0322
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0322
namespace Bench.D0329
namespace D0329
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 17), (3, 4), (3, 17), (3, 18), (4, 5), (4, 13), (4, 18), (5, 6), (5, 13), (6, 7), (6, 12), (6, 13), (7, 8), (7, 12), (8, 9), (8, 12), (8, 16), (9, 10), (9, 14), (9, 15), (9, 16), (10, 11), (10, 14), (11, 14), (11, 19), (12, 13), (12, 16), (13, 15), (13, 16), (13, 18), (14, 15), (14, 18), (14, 19), (15, 16), (15, 18), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 36, 41], [[34, 36, 41]]⟩,
  ⟨[], 1, [37, 38], [[37, 38, 41]]⟩,
  ⟨[(2, 3)], 1, [25, 26], [[25, 26, 37]]⟩,
  ⟨[(0, 3)], 2, [27, 35], [[26, 27, 40], [34, 35, 40]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 35]]⟩,
  ⟨[(4, 5)], 1, [17, 18], [[17, 18, 32]]⟩,
  ⟨[(1, 6)], 1, [12, 13], [[12, 13, 36]]⟩,
  ⟨[(1, 7)], 2, [11, 14], [[11, 12, 15], [14, 15, 18]]⟩,
  ⟨[(3, 6), (4, 7)], 2, [21, 22], [[22, 23, 33], [21, 23, 27]]⟩,
  ⟨[(5, 6)], 2, [16, 19], [[16, 17, 20], [19, 20, 22]]⟩,
  ⟨[(0, 7)], 1, [24, 29], [[24, 25, 29]]⟩,
  ⟨[(2, 8)], 1, [39, 44], [[38, 39, 44]]⟩,
  ⟨[(2, 9)], 2, [28, 31], [[30, 31, 39], [28, 29, 30]]⟩,
  ⟨[(2, 9)], 1, [42, 43], [[42, 43, 44]]⟩,
  ⟨[(1, 10)], 2, [8, 9], [[9, 10, 42], [8, 10, 13]]⟩,
  ⟨[(2, 10)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(1, 9)], 2, [0, 4], [[0, 2, 5], [4, 5, 43]]⟩,
  ⟨[(2, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 2), (1, 9), (2, 10), (3, 9), (4, 9), (5, 9), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[149833, 4425, 36260169, 69814601, 8997193, 17, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [2], [], [0], [], [0, 1], [], [], [], [6], [], [16], [], [], [16, 17], [], [12], [], [12, 13], [], [], [], [], [15], [], [11], [9, 11], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [16, 17, 19], [12, 13, 14], [12, 13, 14, 15, 16, 17, 19, 20, 21, 22], [12, 13, 14, 16, 17, 19, 20], [6, 18], [23], [6, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 5, 6, 7, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [15, 21], [6, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25], [0, 1, 5], [2, 3], [0, 1, 2, 3, 5, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0329


open D0329
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0329
namespace Bench.D0331
namespace D0331
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 16), (1, 19), (2, 3), (2, 16), (3, 4), (3, 14), (3, 16), (4, 5), (4, 12), (4, 14), (5, 6), (5, 12), (6, 7), (6, 12), (6, 17), (7, 8), (7, 17), (7, 18), (8, 9), (8, 13), (8, 18), (9, 10), (9, 13), (9, 15), (10, 11), (10, 15), (11, 15), (11, 19), (12, 14), (12, 17), (13, 14), (13, 15), (13, 16), (13, 18), (13, 19), (14, 16), (14, 17), (14, 18), (15, 19), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 36, 39], [[34, 36, 39]]⟩,
  ⟨[(1, 2)], 1, [38, 43], [[36, 38, 43]]⟩,
  ⟨[(0, 3)], 1, [37, 41], [[34, 37, 41]]⟩,
  ⟨[(2, 4)], 1, [35, 42], [[35, 38, 42]]⟩,
  ⟨[(4, 5)], 1, [26, 27], [[26, 27, 35]]⟩,
  ⟨[(3, 6)], 2, [22, 24], [[23, 24, 37], [22, 23, 26]]⟩,
  ⟨[(3, 6)], 1, [25, 29], [[25, 27, 29]]⟩,
  ⟨[(4, 6)], 2, [28, 31], [[30, 31, 42], [28, 29, 30]]⟩,
  ⟨[(3, 7)], 1, [19, 21], [[19, 21, 24]]⟩,
  ⟨[(2, 7)], 2, [20, 40], [[20, 21, 44], [40, 41, 44]]⟩,
  ⟨[(3, 8)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(0, 7)], 2, [0, 4], [[0, 2, 5], [4, 5, 43]]⟩,
  ⟨[(0, 8)], 1, [16, 18], [[16, 18, 20]]⟩,
  ⟨[(3, 8)], 2, [17, 32], [[32, 33, 40], [17, 18, 33]]⟩,
  ⟨[(1, 9)], 1, [9, 10], [[9, 10, 39]]⟩,
  ⟨[(1, 10)], 2, [8, 12], [[8, 9, 13], [12, 13, 32]]⟩,
  ⟨[(8, 9)], 2, [11, 14], [[11, 12, 15], [14, 15, 17]]⟩,
  ⟨[(0, 9), (1, 10)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(0, 7), (1, 9), (2, 10), (3, 8), (4, 7), (5, 9), (6, 8), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4425, 8997193, 585, 139020617, 17, 280905, 2181449, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [10], [], [0], [], [], [0, 1], [], [], [4], [], [2], [], [2, 3], [], [], [9], [], [], [], [15], [], [20], [], [], [18], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [4, 5], [2, 3, 8], [2, 3, 4, 5, 7, 8, 9, 13, 14, 15, 19, 23], [20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 19, 23, 25], [15, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 19, 23, 24, 25], [0, 1, 6], [2, 3, 4, 5, 7, 8], [2, 3, 4, 5, 7, 8, 9, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25], [10, 11], [9, 13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0331


open D0331
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0331
noncomputable def D0169seed1_0 := weave 18 Bench.D0169.init Bench.D0170.init
noncomputable def D0169seed1_1 := weave 18 Bench.D0171.init Bench.D0174.init
noncomputable def D0169seed1_2 := weave 18 Bench.D0320.init Bench.D0322.init
noncomputable def D0169seed1_3 := weave 18 Bench.D0329.init Bench.D0331.init
noncomputable def D0169seed2_0 := weave 19 D0169seed1_0 D0169seed1_1
noncomputable def D0169seed2_1 := weave 19 D0169seed1_2 D0169seed1_3
noncomputable def D0169seed3_0 := weave 20 D0169seed2_0 D0169seed2_1
theorem D0169v0 : Verified Wide12x3.dims Wide12x3.wires D0169seed3_0 0 D0169seed3_0 := start _ _ _
theorem D0169ck10 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 10 D0169seed3_0 = true := by decide +kernel
theorem D0169v10 : Verified Wide12x3.dims Wide12x3.wires D0169seed3_0 10 (validMask Wide12x3.dims) := chunk_verified (n:=10) Wide12x3.good Wide12x3.perm D0169v0 D0169ck10
theorem D0169split3_0 : Full Wide12x2.dims Wide12x2.wires D0169seed2_0 10 ∧ Full Wide12x2.dims Wide12x2.wires D0169seed2_1 10 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0169v10
theorem D0169split2_0 : Full Wide12x1.dims Wide12x1.wires D0169seed1_0 10 ∧ Full Wide12x1.dims Wide12x1.wires D0169seed1_1 10 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0169split3_0.1
theorem D0169split2_1 : Full Wide12x1.dims Wide12x1.wires D0169seed1_2 10 ∧ Full Wide12x1.dims Wide12x1.wires D0169seed1_3 10 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0169split3_0.2
theorem D0169split1_0 : Full gs net Bench.D0169.init 10 ∧ Full gs net Bench.D0170.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0169split2_0.1
theorem D0169split1_1 : Full gs net Bench.D0171.init 10 ∧ Full gs net Bench.D0174.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0169split2_0.2
theorem D0169split1_2 : Full gs net Bench.D0320.init 10 ∧ Full gs net Bench.D0322.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0169split2_1.1
theorem D0169split1_3 : Full gs net Bench.D0329.init 10 ∧ Full gs net Bench.D0331.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0169split2_1.2
theorem Bench.D0169.result : Certified Bench.D0169.D0169.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0169.program_ok routing D0169split1_0.1
#print axioms Bench.D0169.result
theorem Bench.D0170.result : Certified Bench.D0170.D0170.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0170.program_ok routing D0169split1_0.2
#print axioms Bench.D0170.result
theorem Bench.D0171.result : Certified Bench.D0171.D0171.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0171.program_ok routing D0169split1_1.1
#print axioms Bench.D0171.result
theorem Bench.D0174.result : Certified Bench.D0174.D0174.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0174.program_ok routing D0169split1_1.2
#print axioms Bench.D0174.result
theorem Bench.D0320.result : Certified Bench.D0320.D0320.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0320.program_ok routing D0169split1_2.1
#print axioms Bench.D0320.result
theorem Bench.D0322.result : Certified Bench.D0322.D0322.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0322.program_ok routing D0169split1_2.2
#print axioms Bench.D0322.result
theorem Bench.D0329.result : Certified Bench.D0329.D0329.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0329.program_ok routing D0169split1_3.1
#print axioms Bench.D0329.result
theorem Bench.D0331.result : Certified Bench.D0331.D0331.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0331.program_ok routing D0169split1_3.2
#print axioms Bench.D0331.result
