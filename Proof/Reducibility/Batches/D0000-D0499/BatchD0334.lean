import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0334
namespace D0334
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 12), (1, 19), (2, 3), (2, 12), (3, 4), (3, 12), (3, 17), (4, 5), (4, 17), (5, 6), (5, 17), (5, 18), (6, 7), (6, 18), (7, 8), (7, 16), (7, 18), (8, 9), (8, 13), (8, 15), (8, 16), (9, 10), (9, 15), (10, 11), (10, 14), (10, 15), (11, 14), (11, 19), (12, 13), (12, 14), (12, 17), (12, 19), (13, 14), (13, 15), (13, 16), (13, 17), (14, 15), (14, 19), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 41], [[30, 31, 41]]⟩,
  ⟨[], 1, [33, 35], [[33, 35, 41]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 35], [0, 2, 5]]⟩,
  ⟨[(0, 3)], 1, [32, 36], [[32, 33, 36]]⟩,
  ⟨[], 1, [37, 40], [[36, 37, 40]]⟩,
  ⟨[(4, 5)], 1, [22, 23], [[22, 23, 37]]⟩,
  ⟨[(3, 6)], 1, [34, 39], [[32, 34, 39]]⟩,
  ⟨[(5, 6)], 2, [24, 42], [[22, 24, 38], [38, 39, 42]]⟩,
  ⟨[(3, 7)], 1, [21, 26], [[21, 23, 26]]⟩,
  ⟨[(4, 7)], 2, [25, 28], [[25, 26, 29], [28, 29, 40]]⟩,
  ⟨[(1, 7)], 2, [27], [[27, 28, 30]]⟩,
  ⟨[(3, 7)], 1, [43, 44], [[42, 43, 44]]⟩,
  ⟨[(6, 8)], 2, [18, 20], [[19, 20, 43], [18, 19, 24]]⟩,
  ⟨[(6, 8)], 1, [14, 15], [[14, 15, 44]]⟩,
  ⟨[(6, 8)], 2, [13, 16], [[13, 15, 17], [16, 17, 20]]⟩,
  ⟨[(5, 9)], 1, [9, 10], [[9, 10, 34]]⟩,
  ⟨[(0, 10)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 9), (6, 10)], 2, [8, 11], [[11, 12, 14], [8, 10, 12]]⟩,
  ⟨[(0, 2), (1, 2), (2, 6), (3, 9), (4, 10), (5, 8), (6, 8), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 4532553, 304425289, 8726857, 600393, 1097, 35145, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [22], [], [2], [], [2, 3], [], [], [1], [], [0, 1], [], [], [5], [], [], [5, 6], [], [], [], [9], [], [14], [], [], [12, 14], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20], [2, 3, 4], [21, 22], [12, 13, 14, 18, 19], [18], [9, 15], [0, 1, 5, 6, 7, 8, 9, 10, 15, 16], [12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 5, 6, 7, 8, 10], [5, 6, 8], [0, 1, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0334


open D0334
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0334
namespace Bench.D0335
namespace D0335
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 15), (1, 19), (2, 3), (2, 13), (2, 15), (2, 18), (3, 4), (3, 13), (4, 5), (4, 13), (4, 14), (5, 6), (5, 14), (5, 17), (6, 7), (6, 17), (7, 8), (7, 12), (7, 17), (8, 9), (8, 12), (9, 10), (9, 12), (9, 16), (10, 11), (10, 16), (11, 16), (11, 19), (12, 16), (12, 17), (12, 18), (13, 14), (13, 18), (14, 17), (14, 18), (15, 16), (15, 18), (15, 19), (16, 18), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [39, 40, 42], [[39, 40, 42]]⟩,
  ⟨[(1, 2)], 1, [8, 9], [[8, 9, 40]]⟩,
  ⟨[(2, 3)], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[(0, 3)], 2, [5, 43], [[4, 5, 41], [39, 41, 43]]⟩,
  ⟨[(3, 4)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(3, 4)], 2, [30], [[30, 31, 43]]⟩,
  ⟨[(2, 4)], 1, [7, 36], [[7, 9, 36]]⟩,
  ⟨[(4, 5)], 1, [6, 11], [[6, 7, 11]]⟩,
  ⟨[], 1, [10, 13], [[10, 11, 13]]⟩,
  ⟨[(4, 6)], 2, [14, 38], [[35, 36, 38], [13, 14, 35]]⟩,
  ⟨[], 1, [37, 44], [[37, 38, 44]]⟩,
  ⟨[(1, 7)], 2, [32, 33], [[33, 34, 44], [32, 34, 42]]⟩,
  ⟨[(1, 7), (6, 8)], 2, [12, 17], [[16, 17, 37], [12, 14, 16]]⟩,
  ⟨[], 1, [15, 19], [[15, 17, 19]]⟩,
  ⟨[(6, 8)], 2, [18, 21], [[18, 19, 22], [21, 22, 33]]⟩,
  ⟨[(2, 9)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[(1, 9)], 2, [25, 26], [[26, 27, 32], [25, 27, 29]]⟩,
  ⟨[(2, 9)], 2, [20, 23], [[20, 21, 24], [23, 24, 26]]⟩,
  ⟨[(0, 3), (1, 3), (2, 5), (3, 4), (4, 7), (5, 6), (6, 8), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2397257, 137, 17481, 17, 143955017, 136265, 521, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [20], [], [], [23], [], [], [16], [], [15, 16], [], [], [9], [], [], [7], [], [], [5, 7], [], [0], [], [0, 1], [], [], [3], [3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25], [0, 1, 2], [5, 6, 7], [5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17], [14, 15, 16], [17], [8, 9], [13, 14, 15, 16, 17], [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 23, 24, 25], [23, 24], [20, 21], [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25], [8, 9, 12, 13, 14, 15, 16, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0335


open D0335
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0335
namespace Bench.D0341
namespace D0341
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 14), (1, 19), (2, 3), (2, 12), (2, 14), (3, 4), (3, 12), (4, 5), (4, 12), (4, 17), (5, 6), (5, 17), (6, 7), (6, 16), (6, 17), (7, 8), (7, 16), (7, 18), (8, 9), (8, 13), (8, 18), (9, 10), (9, 13), (10, 11), (10, 13), (10, 15), (11, 15), (11, 19), (12, 14), (12, 16), (12, 17), (12, 18), (13, 15), (13, 18), (14, 15), (14, 18), (14, 19), (15, 18), (15, 19), (16, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 40, 42], [[38, 40, 42]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 42]]⟩,
  ⟨[(0, 3)], 1, [39, 41], [[38, 39, 41]]⟩,
  ⟨[(2, 4)], 1, [27, 29], [[27, 29, 30]]⟩,
  ⟨[(2, 4)], 2, [28, 37], [[36, 37, 41], [28, 29, 36]]⟩,
  ⟨[(4, 5)], 1, [25, 26], [[25, 26, 28]]⟩,
  ⟨[(4, 5)], 2, [22, 24], [[22, 23, 26], [23, 24, 37]]⟩,
  ⟨[(0, 6)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(1, 5)], 2, [0, 4], [[4, 5, 40], [0, 2, 5]]⟩,
  ⟨[(3, 6)], 1, [32, 35], [[32, 35, 39]]⟩,
  ⟨[(3, 7)], 2, [3, 7], [[7, 8, 32], [3, 4, 8]]⟩,
  ⟨[(3, 7)], 1, [33, 44], [[33, 35, 44]]⟩,
  ⟨[(0, 7)], 2, [19, 20], [[20, 21, 44], [19, 21, 24]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 20]]⟩,
  ⟨[(0, 8)], 2, [18, 34], [[17, 18, 43], [33, 34, 43]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 34]]⟩,
  ⟨[(3, 10)], 2, [6, 9], [[6, 7, 10], [9, 10, 12]]⟩,
  ⟨[(3, 9), (8, 10)], 2, [11, 14], [[14, 15, 18], [11, 13, 15]]⟩,
  ⟨[(0, 5), (1, 6), (2, 3), (3, 8), (4, 9), (5, 10), (6, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 8997449, 17, 575228489, 150089, 8777, 2181705, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [15], [], [], [12], [], [2], [], [2, 3], [], [], [1], [], [], [0, 1], [], [7], [], [], [], [9], [], [17], [], [17, 19], [], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25], [11, 12], [0, 1, 2, 3, 4, 5, 6], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10], [17, 19, 21], [9, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13], [14, 15], [9, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 25], [0, 1, 5], [7, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0341


open D0341
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0341
namespace Bench.D0343
namespace D0343
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 16), (1, 19), (2, 3), (2, 12), (2, 14), (2, 16), (3, 4), (3, 14), (4, 5), (4, 13), (4, 14), (5, 6), (5, 13), (6, 7), (6, 13), (6, 18), (7, 8), (7, 17), (7, 18), (8, 9), (8, 17), (9, 10), (9, 15), (9, 17), (10, 11), (10, 15), (11, 15), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 18), (15, 16), (15, 17), (15, 19), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 43], [[4, 5, 43]]⟩,
  ⟨[(0, 2)], 2, [30, 40], [[40, 42, 43], [30, 31, 42]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 40]]⟩,
  ⟨[(0, 3)], 2, [3, 7], [[7, 9, 35], [3, 4, 9]]⟩,
  ⟨[(0, 4)], 1, [36, 41], [[34, 36, 41]]⟩,
  ⟨[(0, 5)], 1, [8, 33], [[7, 8, 33]]⟩,
  ⟨[(4, 6)], 1, [37, 44], [[36, 37, 44]]⟩,
  ⟨[(4, 7)], 2, [38, 39], [[32, 33, 38], [32, 37, 39]]⟩,
  ⟨[(0, 7)], 1, [26, 27], [[26, 27, 41]]⟩,
  ⟨[(2, 8)], 2, [25, 28], [[25, 26, 29], [28, 29, 30]]⟩,
  ⟨[(4, 8)], 1, [21, 22], [[21, 22, 44]]⟩,
  ⟨[(0, 8)], 2, [17, 18], [[17, 19, 22], [18, 19, 39]]⟩,
  ⟨[(0, 8), (2, 9)], 2, [20, 23], [[23, 24, 27], [20, 21, 24]]⟩,
  ⟨[(2, 9)], 1, [15, 16], [[15, 16, 18]]⟩,
  ⟨[(6, 9)], 2, [12, 14], [[13, 14, 38], [12, 13, 16]]⟩,
  ⟨[(5, 9)], 2, [6, 10], [[10, 11, 14], [6, 8, 11]]⟩,
  ⟨[(0, 1), (1, 3), (2, 9), (3, 10), (4, 5), (5, 6), (6, 10), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 9289, 265, 76715081, 17, 2266185, 562249, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [24], [], [], [], [19], [], [1], [], [], [0, 1], [], [3], [], [3, 4], [], [], [], [7], [], [6], [], [], [5, 6], [], [10], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 13, 16], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17], [18, 19], [0, 1, 2, 3, 4, 7, 8, 9, 13, 14, 15, 16], [0, 1, 2, 3, 4, 8, 13, 14, 16], [0, 1, 2], [3, 4, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20], [5, 6, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24], [23, 24], [7, 9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0343


open D0343
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0343
namespace Bench.D0344
namespace D0344
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 18), (3, 4), (3, 14), (3, 18), (4, 5), (4, 12), (4, 14), (5, 6), (5, 12), (6, 7), (6, 12), (6, 17), (7, 8), (7, 17), (8, 9), (8, 16), (8, 17), (9, 10), (9, 13), (9, 15), (9, 16), (10, 11), (10, 15), (11, 15), (11, 19), (12, 13), (12, 14), (12, 16), (12, 17), (13, 14), (13, 15), (13, 16), (13, 18), (13, 19), (14, 18), (15, 19), (16, 17), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 42], [[30, 31, 42]]⟩,
  ⟨[], 1, [37, 40], [[37, 40, 42]]⟩,
  ⟨[], 1, [39, 44], [[39, 40, 44]]⟩,
  ⟨[(0, 3)], 2, [0, 4], [[4, 5, 44], [0, 2, 5]]⟩,
  ⟨[(0, 4)], 1, [36, 41], [[36, 39, 41]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 41]]⟩,
  ⟨[(5, 6)], 1, [8, 13], [[8, 9, 13]]⟩,
  ⟨[(4, 6)], 2, [12, 32], [[12, 13, 33], [32, 33, 36]]⟩,
  ⟨[(2, 7)], 1, [25, 26], [[25, 26, 37]]⟩,
  ⟨[(2, 8)], 2, [27, 34], [[25, 27, 38], [32, 34, 38]]⟩,
  ⟨[(1, 7), (2, 8)], 2, [24, 28], [[28, 29, 30], [24, 26, 29]]⟩,
  ⟨[(2, 8)], 1, [35, 43], [[34, 35, 43]]⟩,
  ⟨[(1, 8)], 2, [21, 23], [[21, 22, 27], [22, 23, 43]]⟩,
  ⟨[(1, 9)], 1, [17, 18], [[17, 18, 35]]⟩,
  ⟨[(1, 9)], 2, [16, 19], [[19, 20, 23], [16, 18, 20]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(1, 9), (6, 10)], 2, [11, 14], [[14, 15, 17], [11, 12, 15]]⟩,
  ⟨[(0, 3), (2, 6), (3, 4), (4, 9), (5, 10), (6, 9), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4425, 36260169, 585, 69814601, 4802889, 280905, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [21], [], [3], [], [], [2, 3], [], [], [17], [], [1], [], [0, 1], [], [], [5], [], [], [4, 5], [], [], [], [7], [], [11], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 4, 5, 6, 7, 8, 9, 12, 13], [15, 17], [0, 1, 4, 5, 6, 8, 9], [0, 1, 6], [0, 1, 4, 5, 6, 7, 8, 9, 12, 13, 15, 16, 17], [14], [7, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22], [2, 3, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [4, 5, 8], [20, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0344


open D0344
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0344
namespace Bench.D0346
namespace D0346
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 17), (3, 4), (3, 13), (3, 17), (4, 5), (4, 12), (4, 13), (5, 6), (5, 12), (6, 7), (6, 12), (6, 15), (7, 8), (7, 15), (8, 9), (8, 14), (8, 15), (8, 16), (9, 10), (9, 14), (10, 11), (10, 14), (10, 18), (11, 18), (11, 19), (12, 13), (12, 15), (12, 16), (13, 16), (13, 17), (14, 16), (14, 18), (15, 16), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [28, 29, 38], [[28, 29, 38]]⟩,
  ⟨[], 1, [37, 41], [[37, 38, 41]]⟩,
  ⟨[], 1, [40, 42], [[40, 41, 42]]⟩,
  ⟨[(1, 4)], 1, [27, 30], [[27, 29, 30]]⟩,
  ⟨[(1, 4)], 2, [31, 43], [[42, 43, 44], [30, 31, 44]]⟩,
  ⟨[(0, 5)], 1, [25, 26], [[25, 26, 28]]⟩,
  ⟨[(2, 5)], 2, [21, 24], [[21, 22, 26], [22, 24, 37]]⟩,
  ⟨[(3, 6)], 1, [35, 36], [[35, 36, 40]]⟩,
  ⟨[(6, 7)], 1, [32, 34], [[32, 34, 35]]⟩,
  ⟨[(3, 7)], 2, [23, 33], [[23, 24, 39], [33, 34, 39]]⟩,
  ⟨[(4, 8)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(0, 7)], 2, [0, 4], [[0, 2, 5], [4, 5, 43]]⟩,
  ⟨[(3, 8)], 1, [12, 13], [[12, 13, 32]]⟩,
  ⟨[(6, 8)], 2, [8, 10], [[8, 9, 13], [9, 10, 36]]⟩,
  ⟨[(3, 8)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(4, 9)], 1, [17, 18], [[17, 18, 33]]⟩,
  ⟨[(0, 9)], 2, [16, 19], [[19, 20, 23], [16, 18, 20]]⟩,
  ⟨[(0, 9), (6, 10)], 2, [11, 14], [[11, 12, 15], [14, 15, 17]]⟩,
  ⟨[(0, 7), (1, 8), (2, 4), (4, 9), (5, 10), (6, 7), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4425, 585, 4802889, 280905, 17385801, 17, 573131081, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [10], [], [5], [], [], [5, 6], [], [], [7], [], [0], [], [0, 1], [], [], [3], [], [], [2, 3], [], [], [17], [], [17, 19], [], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [7, 9], [0, 1, 4], [0, 1, 2, 3, 4, 13, 14], [0, 1, 2, 3, 4, 7, 9, 13, 14, 15], [5, 6, 8], [18], [17, 19, 25], [2, 3, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16], [17, 18, 19, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 23, 24, 25], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0346


open D0346
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0346
namespace Bench.D0355
namespace D0355
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 18), (1, 19), (2, 3), (2, 19), (3, 4), (3, 12), (3, 19), (4, 5), (4, 12), (4, 17), (5, 6), (5, 13), (5, 17), (6, 7), (6, 13), (7, 8), (7, 13), (7, 15), (7, 16), (8, 9), (8, 16), (8, 20), (9, 10), (9, 20), (10, 11), (10, 14), (10, 20), (11, 14), (11, 18), (12, 14), (12, 15), (12, 16), (12, 17), (12, 19), (13, 15), (13, 17), (14, 16), (14, 18), (14, 19), (14, 20), (15, 16), (15, 17), (16, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [14, 15, 18], [[14, 15, 18]]⟩,
  ⟨[], 1, [17, 20], [[17, 18, 20]]⟩,
  ⟨[], 1, [21, 38], [[20, 21, 38]]⟩,
  ⟨[(1, 3)], 2, [16, 45], [[38, 39, 45], [15, 16, 39]]⟩,
  ⟨[(3, 4)], 1, [11, 13], [[11, 13, 16]]⟩,
  ⟨[(3, 4)], 2, [12, 34], [[12, 13, 36], [34, 36, 45]]⟩,
  ⟨[(4, 5)], 1, [8, 9], [[8, 9, 12]]⟩,
  ⟨[(4, 6)], 1, [35, 44], [[34, 35, 44]]⟩,
  ⟨[(4, 7)], 1, [10, 37], [[9, 10, 37]]⟩,
  ⟨[(6, 7)], 2, [40, 42], [[33, 35, 40], [33, 37, 42]]⟩,
  ⟨[(1, 7), (4, 8)], 2, [22], [[21, 22, 44]]⟩,
  ⟨[(1, 7)], 1, [43, 46], [[40, 43, 46]]⟩,
  ⟨[(1, 7)], 2, [19, 25], [[24, 25, 46], [19, 22, 24]]⟩,
  ⟨[], 1, [23, 27], [[23, 25, 27]]⟩,
  ⟨[(1, 8)], 2, [26, 29], [[26, 27, 30], [29, 30, 43]]⟩,
  ⟨[(4, 9)], 1, [41, 47], [[41, 42, 47]]⟩,
  ⟨[(4, 10)], 2, [28, 32], [[28, 29, 31], [31, 32, 41]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(4, 9)], 2, [0, 5], [[0, 2, 4], [4, 5, 47]]⟩,
  ⟨[(6, 9)], 2, [3, 6], [[6, 7, 10], [3, 5, 7]]⟩,
  ⟨[(0, 6), (1, 9), (2, 10), (3, 5), (4, 5), (5, 6), (6, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 35145, 613042505, 2246985, 4344137, 8521, 4, 33, 34228553],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [2], [], [], [1], [], [], [0, 1], [], [19], [], [], [], [22], [], [27], [], [26, 27], [], [], [], [12], [], [], [10], [], [], [8, 10], [5], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [19, 20, 21, 22, 23, 24, 25, 26, 27], [14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [19, 20], [0, 1, 17], [25, 26, 27], [22, 24], [8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [8, 9, 10], [14], [22, 23, 24, 25, 26, 27], [11, 12], [2, 3]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0355


open D0355
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0355
namespace Bench.D0361
namespace D0361
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 14), (1, 18), (1, 20), (2, 3), (2, 14), (3, 4), (3, 12), (3, 14), (4, 5), (4, 12), (5, 6), (5, 12), (5, 16), (5, 17), (6, 7), (6, 16), (7, 8), (7, 16), (7, 19), (8, 9), (8, 19), (9, 10), (9, 13), (9, 19), (10, 11), (10, 13), (10, 15), (11, 15), (11, 18), (12, 14), (12, 17), (13, 14), (13, 15), (13, 17), (13, 19), (13, 20), (14, 17), (14, 20), (15, 18), (15, 20), (16, 17), (16, 19), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [42, 43, 47], [[42, 43, 47]]⟩,
  ⟨[(1, 2)], 1, [36, 39], [[36, 39, 43]]⟩,
  ⟨[(0, 3)], 1, [31, 32], [[31, 32, 42]]⟩,
  ⟨[(2, 4)], 2, [28, 29], [[28, 30, 31], [29, 30, 36]]⟩,
  ⟨[(0, 4)], 1, [35, 41], [[35, 39, 41]]⟩,
  ⟨[(1, 4)], 2, [4, 5], [[5, 6, 47], [4, 6, 41]]⟩,
  ⟨[(1, 5)], 1, [37, 40], [[35, 37, 40]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 40]]⟩,
  ⟨[(6, 7)], 1, [10, 11], [[10, 11, 33]]⟩,
  ⟨[(4, 7)], 2, [3, 7], [[7, 8, 11], [3, 4, 8]]⟩,
  ⟨[(2, 8)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(1, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(5, 7)], 1, [38, 46], [[37, 38, 46]]⟩,
  ⟨[], 1, [44, 45], [[44, 45, 46]]⟩,
  ⟨[(6, 9)], 2, [15, 16], [[16, 17, 44], [15, 17, 34]]⟩,
  ⟨[(4, 9)], 2, [9, 12], [[9, 10, 13], [12, 13, 15]]⟩,
  ⟨[(0, 8), (7, 9)], 2, [25, 27], [[26, 27, 38], [25, 26, 29]]⟩,
  ⟨[(6, 9)], 1, [21, 22], [[21, 22, 45]]⟩,
  ⟨[(4, 10)], 2, [14, 18], [[18, 19, 21], [14, 16, 19]]⟩,
  ⟨[(4, 9), (6, 10)], 2, [20, 23], [[20, 22, 24], [23, 24, 27]]⟩,
  ⟨[(0, 5), (3, 5), (4, 7), (5, 7), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1161, 76829321, 17, 1117016713, 70281, 135817, 4, 4477577, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [13], [], [], [16], [], [], [15, 16], [], [7], [], [7, 8], [], [], [], [3], [], [2, 3], [], [], [0], [], [], [0, 1], [], [6], [], [23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [15, 16, 17], [7, 8, 10], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19], [6, 24], [0, 1, 2, 3, 4, 5, 9, 11, 12], [0, 1, 5], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 21, 22], [7, 8, 10, 15, 16, 17, 18], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 21, 22, 24, 26], [9], [2, 3, 4], [2, 3, 4, 9, 11], [13, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0361


open D0361
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0361
noncomputable def D0334seed1_0 := weave 18 Bench.D0334.init Bench.D0335.init
noncomputable def D0334seed1_1 := weave 18 Bench.D0341.init Bench.D0343.init
noncomputable def D0334seed1_2 := weave 18 Bench.D0344.init Bench.D0346.init
noncomputable def D0334seed1_3 := weave 18 Bench.D0355.init Bench.D0361.init
noncomputable def D0334seed2_0 := weave 19 D0334seed1_0 D0334seed1_1
noncomputable def D0334seed2_1 := weave 19 D0334seed1_2 D0334seed1_3
noncomputable def D0334seed3_0 := weave 20 D0334seed2_0 D0334seed2_1
theorem D0334v0 : Verified Wide12x3.dims Wide12x3.wires D0334seed3_0 0 D0334seed3_0 := start _ _ _
theorem D0334ck10 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 10 D0334seed3_0 = true := by decide +kernel
theorem D0334v10 : Verified Wide12x3.dims Wide12x3.wires D0334seed3_0 10 (validMask Wide12x3.dims) := chunk_verified (n:=10) Wide12x3.good Wide12x3.perm D0334v0 D0334ck10
theorem D0334split3_0 : Full Wide12x2.dims Wide12x2.wires D0334seed2_0 10 ∧ Full Wide12x2.dims Wide12x2.wires D0334seed2_1 10 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0334v10
theorem D0334split2_0 : Full Wide12x1.dims Wide12x1.wires D0334seed1_0 10 ∧ Full Wide12x1.dims Wide12x1.wires D0334seed1_1 10 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0334split3_0.1
theorem D0334split2_1 : Full Wide12x1.dims Wide12x1.wires D0334seed1_2 10 ∧ Full Wide12x1.dims Wide12x1.wires D0334seed1_3 10 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0334split3_0.2
theorem D0334split1_0 : Full gs net Bench.D0334.init 10 ∧ Full gs net Bench.D0335.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0334split2_0.1
theorem D0334split1_1 : Full gs net Bench.D0341.init 10 ∧ Full gs net Bench.D0343.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0334split2_0.2
theorem D0334split1_2 : Full gs net Bench.D0344.init 10 ∧ Full gs net Bench.D0346.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0334split2_1.1
theorem D0334split1_3 : Full gs net Bench.D0355.init 10 ∧ Full gs net Bench.D0361.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0334split2_1.2
theorem Bench.D0334.result : Certified Bench.D0334.D0334.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0334.program_ok routing D0334split1_0.1
#print axioms Bench.D0334.result
theorem Bench.D0335.result : Certified Bench.D0335.D0335.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0335.program_ok routing D0334split1_0.2
#print axioms Bench.D0335.result
theorem Bench.D0341.result : Certified Bench.D0341.D0341.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0341.program_ok routing D0334split1_1.1
#print axioms Bench.D0341.result
theorem Bench.D0343.result : Certified Bench.D0343.D0343.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0343.program_ok routing D0334split1_1.2
#print axioms Bench.D0343.result
theorem Bench.D0344.result : Certified Bench.D0344.D0344.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0344.program_ok routing D0334split1_2.1
#print axioms Bench.D0344.result
theorem Bench.D0346.result : Certified Bench.D0346.D0346.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0346.program_ok routing D0334split1_2.2
#print axioms Bench.D0346.result
theorem Bench.D0355.result : Certified Bench.D0355.D0355.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0355.program_ok routing D0334split1_3.1
#print axioms Bench.D0355.result
theorem Bench.D0361.result : Certified Bench.D0361.D0361.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0361.program_ok routing D0334split1_3.2
#print axioms Bench.D0361.result
