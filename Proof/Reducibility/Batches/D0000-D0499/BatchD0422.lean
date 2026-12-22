import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0422
namespace D0422
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 18), (1, 19), (2, 3), (2, 16), (2, 19), (3, 4), (3, 16), (4, 5), (4, 13), (4, 16), (5, 6), (5, 13), (5, 15), (6, 7), (6, 15), (7, 8), (7, 14), (7, 15), (8, 9), (8, 14), (9, 10), (9, 12), (9, 14), (10, 11), (10, 12), (11, 12), (11, 18), (12, 13), (12, 14), (12, 17), (12, 18), (13, 14), (13, 15), (13, 16), (13, 17), (14, 15), (16, 17), (16, 19), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [7, 8, 41], [[7, 8, 41]]⟩,
  ⟨[], 1, [40, 43], [[40, 41, 43]]⟩,
  ⟨[(2, 3)], 1, [37, 38], [[37, 38, 40]]⟩,
  ⟨[(0, 4)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(3, 4)], 2, [9, 12], [[12, 13, 37], [9, 10, 13]]⟩,
  ⟨[(1, 5)], 1, [3, 5], [[3, 5, 8]]⟩,
  ⟨[(2, 5)], 2, [4, 42], [[42, 43, 44], [4, 5, 44]]⟩,
  ⟨[(0, 5)], 2, [31, 34], [[31, 33, 38], [33, 34, 42]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 34]]⟩,
  ⟨[], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(0, 6)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(5, 6)], 1, [32, 35], [[31, 32, 35]]⟩,
  ⟨[(0, 7)], 1, [27, 28], [[27, 28, 29]]⟩,
  ⟨[(6, 7)], 2, [24, 26], [[24, 25, 28], [25, 26, 32]]⟩,
  ⟨[(0, 8)], 1, [36, 39], [[35, 36, 39]]⟩,
  ⟨[(1, 9)], 2, [11, 16], [[15, 16, 36], [11, 12, 15]]⟩,
  ⟨[(1, 9)], 1, [20, 21], [[20, 21, 39]]⟩,
  ⟨[(1, 9)], 2, [14, 17], [[14, 16, 18], [17, 18, 21]]⟩,
  ⟨[(0, 9), (1, 10)], 2, [19, 22], [[19, 20, 23], [22, 23, 26]]⟩,
  ⟨[(0, 5), (1, 2), (2, 3), (3, 4), (4, 8), (6, 8), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[38423113, 4681, 1198665, 68169, 137, 8628357705, 4, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [12], [], [], [], [19], [], [22], [], [], [21, 22], [], [6], [], [], [2], [], [], [2, 3], [], [0], [], [], [0, 1], [], [8], [8, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 9, 11], [0, 1, 9], [], [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [2, 3, 4, 5, 6, 7], [5, 6], [20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 15], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 15, 20, 21, 22, 23], [19, 25], [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 15, 19, 20, 21, 22, 23, 24, 25], [12, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0422


open D0422
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0422
namespace Bench.D0423
namespace D0423
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 15), (1, 2), (1, 15), (1, 19), (2, 3), (2, 16), (2, 19), (3, 4), (3, 13), (3, 16), (4, 5), (4, 13), (5, 6), (5, 13), (5, 14), (6, 7), (6, 14), (7, 8), (7, 12), (7, 14), (8, 9), (8, 12), (9, 10), (9, 12), (9, 18), (10, 11), (10, 18), (11, 15), (11, 18), (12, 14), (12, 16), (12, 17), (12, 18), (13, 14), (13, 16), (14, 16), (15, 17), (15, 18), (15, 19), (16, 17), (16, 19), (17, 18), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [7, 8, 42], [[7, 8, 42]]⟩,
  ⟨[(1, 2)], 1, [3, 5], [[3, 5, 8]]⟩,
  ⟨[], 1, [4, 40], [[4, 5, 40]]⟩,
  ⟨[(1, 3)], 2, [38, 41], [[41, 42, 44], [38, 40, 44]]⟩,
  ⟨[(3, 4)], 1, [39, 43], [[38, 39, 43]]⟩,
  ⟨[(3, 4)], 2, [32, 34], [[33, 34, 43], [32, 33, 41]]⟩,
  ⟨[(1, 5)], 1, [0, 2], [[0, 2, 4]]⟩,
  ⟨[], 1, [29], [[1, 2, 29]]⟩,
  ⟨[(3, 5)], 2, [30], [[29, 30, 39]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 30]]⟩,
  ⟨[(1, 5)], 2, [24, 25], [[25, 26, 34], [24, 26, 28]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 25]]⟩,
  ⟨[], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[(4, 7)], 2, [21, 37], [[31, 32, 37], [20, 21, 31]]⟩,
  ⟨[(0, 8)], 1, [6, 11], [[6, 7, 11]]⟩,
  ⟨[(0, 8)], 2, [10, 35], [[35, 36, 37], [10, 11, 36]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 35]]⟩,
  ⟨[(8, 10)], 2, [9, 12], [[12, 13, 15], [9, 10, 13]]⟩,
  ⟨[(7, 9), (8, 10)], 2, [14, 17], [[14, 16, 18], [17, 18, 21]]⟩,
  ⟨[(0, 3), (1, 2), (2, 3), (3, 7), (4, 8), (5, 9), (6, 10), (7, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1200713, 1097, 70217, 4, 137, 8591135305, 71979593, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [17], [], [], [], [24], [], [], [7], [], [3], [], [2, 3], [], [], [0], [], [], [0, 1], [], [10], [], [10, 11], [], [], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25], [13, 14], [0, 1, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [], [10, 11, 12], [2, 3, 4], [6, 7], [2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 19, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18, 19, 20, 21, 22, 23, 24, 25], [17, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 19], [24, 25], [10, 11, 12, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 19, 21, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0423


open D0423
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0423
namespace Bench.D0802
namespace D0802
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 17), (2, 18), (3, 4), (3, 15), (3, 17), (4, 5), (4, 15), (5, 6), (5, 13), (5, 15), (6, 7), (6, 13), (6, 14), (7, 8), (7, 14), (8, 9), (8, 12), (8, 14), (9, 10), (9, 12), (10, 11), (10, 12), (10, 16), (11, 16), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (13, 14), (13, 15), (15, 16), (15, 17), (16, 17), (16, 18), (16, 19), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 44], [[4, 5, 44]]⟩,
  ⟨[(0, 2)], 2, [30, 41], [[30, 31, 42], [41, 42, 44]]⟩,
  ⟨[(2, 3)], 1, [27, 29], [[27, 29, 30]]⟩,
  ⟨[], 1, [28, 35], [[28, 29, 35]]⟩,
  ⟨[], 1, [34, 38], [[34, 35, 38]]⟩,
  ⟨[(2, 5)], 2, [39, 43], [[40, 41, 43], [38, 39, 40]]⟩,
  ⟨[(0, 5)], 2, [3, 7], [[3, 4, 8], [7, 8, 43]]⟩,
  ⟨[(0, 5)], 2, [6, 10], [[6, 7, 11], [10, 11, 39]]⟩,
  ⟨[], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[], 1, [12, 16], [[12, 13, 16]]⟩,
  ⟨[(2, 7)], 2, [15, 32], [[15, 16, 37], [32, 34, 37]]⟩,
  ⟨[], 1, [33, 36], [[32, 33, 36]]⟩,
  ⟨[(7, 8)], 2, [14, 19], [[18, 19, 36], [14, 15, 18]]⟩,
  ⟨[(7, 9)], 1, [23, 24], [[23, 24, 33]]⟩,
  ⟨[(7, 9)], 2, [17, 20], [[20, 21, 24], [17, 19, 21]]⟩,
  ⟨[(4, 9), (7, 10)], 2, [22, 25], [[22, 23, 26], [25, 26, 28]]⟩,
  ⟨[(0, 1), (2, 5), (3, 6), (4, 5), (5, 8), (6, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9589321, 37449, 545353, 1097, 575820361, 137, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [24], [], [], [14], [], [], [12], [], [11], [], [], [10, 11], [], [6], [], [], [3], [], [], [2, 3], [], [0], [], [0, 1], [], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [2, 3, 4, 5, 6, 7], [2, 3, 4], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 19], [5, 6], [8, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19], [12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24], [14, 15], [23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0802


open D0802
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0802
namespace Bench.D0803
namespace D0803
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 13), (1, 2), (1, 13), (1, 16), (2, 3), (2, 16), (2, 17), (3, 4), (3, 17), (4, 5), (4, 14), (4, 17), (5, 6), (5, 14), (5, 15), (6, 7), (6, 15), (6, 18), (7, 8), (7, 18), (8, 9), (8, 18), (8, 19), (9, 10), (9, 12), (9, 19), (10, 11), (10, 12), (11, 12), (11, 13), (12, 13), (12, 15), (12, 16), (12, 19), (13, 16), (14, 15), (14, 16), (14, 17), (15, 16), (15, 18), (15, 19), (16, 17), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [41, 42, 44], [[41, 42, 44]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 44]]⟩,
  ⟨[(1, 3)], 1, [33, 35], [[33, 35, 42]]⟩,
  ⟨[(1, 3)], 2, [22, 26], [[22, 24, 27], [26, 27, 35]]⟩,
  ⟨[(0, 4)], 1, [18, 19], [[18, 19, 41]]⟩,
  ⟨[(4, 5)], 1, [14, 16], [[14, 16, 18]]⟩,
  ⟨[], 1, [15, 37], [[15, 16, 37]]⟩,
  ⟨[(1, 6)], 2, [34, 38], [[33, 34, 40], [37, 38, 40]]⟩,
  ⟨[(2, 6), (4, 7)], 2, [17, 20], [[20, 21, 23], [17, 19, 21]]⟩,
  ⟨[(2, 7)], 1, [32, 36], [[32, 34, 36]]⟩,
  ⟨[(7, 8)], 1, [30, 31], [[30, 31, 32]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(7, 8)], 2, [0, 5], [[4, 5, 36], [0, 2, 4]]⟩,
  ⟨[(4, 9)], 1, [39, 43], [[38, 39, 43]]⟩,
  ⟨[(4, 9)], 2, [3, 8], [[7, 8, 43], [3, 5, 7]]⟩,
  ⟨[(1, 9), (4, 10)], 2, [11, 13], [[11, 12, 15], [12, 13, 39]]⟩,
  ⟨[(0, 9), (7, 10)], 2, [25, 28], [[28, 29, 30], [25, 26, 29]]⟩,
  ⟨[(4, 9), (7, 10)], 2, [6, 9], [[6, 8, 10], [9, 10, 13]]⟩,
  ⟨[(0, 8), (2, 9), (3, 10), (4, 8), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[72501833, 4, 4681, 68169, 33, 265, 543305, 17975881],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [10], [], [], [7], [], [], [0], [], [], [0, 1], [], [4], [], [], [19], [], [], [15], [], [14, 15], [], [], [], [21], [], [3], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [14, 15, 19, 20, 21, 22, 23, 24, 25], [0, 1, 4, 5, 6, 7, 8, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [21, 22], [9, 10], [4, 18], [0, 1, 5, 6, 7, 8], [0, 1, 5], [0, 1, 4, 5, 6, 7, 8, 17, 18], [19, 20], [14, 15, 19, 20, 24, 25], [6, 7], [14, 15, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0803


open D0803
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0803
namespace Bench.D0808
namespace D0808
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 17), (1, 19), (2, 3), (2, 18), (2, 19), (3, 4), (3, 18), (4, 5), (4, 13), (4, 18), (5, 6), (5, 13), (5, 16), (6, 7), (6, 14), (6, 16), (7, 8), (7, 14), (8, 9), (8, 12), (8, 14), (8, 15), (9, 10), (9, 12), (10, 11), (10, 12), (10, 20), (11, 17), (11, 20), (12, 13), (12, 15), (12, 19), (12, 20), (13, 15), (13, 16), (13, 18), (13, 19), (14, 15), (14, 16), (15, 16), (17, 19), (17, 20), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [7, 8, 46], [[7, 8, 46]]⟩,
  ⟨[(1, 2)], 1, [3, 5], [[3, 5, 8]]⟩,
  ⟨[], 1, [4, 44], [[4, 5, 44]]⟩,
  ⟨[(1, 4)], 1, [39, 40], [[39, 40, 46]]⟩,
  ⟨[], 1, [33, 35], [[33, 35, 40]]⟩,
  ⟨[(1, 5)], 2, [36, 45], [[44, 45, 47], [35, 36, 47]]⟩,
  ⟨[(5, 6)], 1, [29, 30], [[29, 30, 36]]⟩,
  ⟨[(6, 7)], 1, [26, 27], [[26, 27, 29]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 27]]⟩,
  ⟨[(1, 8)], 2, [25, 37], [[33, 34, 37], [23, 25, 34]]⟩,
  ⟨[(5, 8), (6, 9)], 2, [28, 31], [[31, 32, 45], [28, 30, 32]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(3, 8)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(4, 8)], 1, [12, 13], [[12, 13, 39]]⟩,
  ⟨[(8, 9)], 1, [11, 15], [[11, 12, 15]]⟩,
  ⟨[(6, 9)], 2, [16, 43], [[37, 38, 43], [15, 16, 38]]⟩,
  ⟨[(0, 9), (8, 10)], 2, [6, 9], [[9, 10, 13], [6, 7, 10]]⟩,
  ⟨[(5, 9), (8, 10)], 2, [24, 42], [[24, 25, 41], [41, 42, 43]]⟩,
  ⟨[(0, 9)], 2, [14, 18], [[18, 19, 42], [14, 16, 19]]⟩,
  ⟨[(0, 9)], 2, [17, 20], [[20, 21, 24], [17, 18, 21]]⟩,
  ⟨[(0, 4), (1, 2), (2, 5), (3, 8), (4, 6), (5, 6), (6, 9), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9587273, 4681, 281161, 34753097, 68169, 4, 137, 33, 1146243657],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [12], [], [], [], [26], [], [7], [], [], [6, 7], [], [10], [], [], [], [3], [], [1], [], [], [0, 1], [], [], [18], [], [18, 19], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [15], [0, 1, 2, 3, 4, 5, 8, 9, 10, 16, 17], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 23, 24, 26, 27], [18, 19, 20], [0, 1, 2, 3, 4, 5, 8, 9, 10], [9, 10], [6, 7, 11], [6, 7, 11, 24, 26, 27], [0, 1, 4], [2, 3], [0, 1, 2, 3, 4, 5], [12, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0808


open D0808
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0808
namespace Bench.D1615
namespace D1615
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 14), (1, 19), (1, 20), (2, 3), (2, 14), (2, 15), (3, 4), (3, 15), (4, 5), (4, 15), (4, 16), (5, 6), (5, 16), (5, 17), (5, 19), (6, 7), (6, 17), (7, 8), (7, 13), (7, 17), (8, 9), (8, 13), (8, 18), (9, 10), (9, 18), (10, 11), (10, 12), (10, 18), (11, 12), (11, 20), (12, 13), (12, 18), (12, 19), (12, 20), (13, 17), (13, 18), (13, 19), (14, 15), (14, 16), (14, 19), (15, 16), (16, 19), (17, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 37, 47], [[36, 37, 47]]⟩,
  ⟨[], 1, [5, 6], [[5, 6, 47]]⟩,
  ⟨[(2, 3)], 1, [4, 43], [[4, 5, 43]]⟩,
  ⟨[(0, 4)], 1, [34, 40], [[34, 36, 40]]⟩,
  ⟨[(0, 5)], 1, [42, 45], [[42, 43, 45]]⟩,
  ⟨[], 1, [16, 18], [[16, 18, 45]]⟩,
  ⟨[(0, 6)], 2, [17, 38], [[38, 40, 46], [17, 18, 46]]⟩,
  ⟨[(1, 7)], 1, [32, 33], [[32, 33, 37]]⟩,
  ⟨[], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(2, 7)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(5, 7)], 1, [41, 44], [[41, 42, 44]]⟩,
  ⟨[(3, 8)], 2, [3, 9], [[8, 9, 41], [3, 4, 8]]⟩,
  ⟨[(0, 7), (3, 8)], 2, [12, 13], [[12, 14, 16], [13, 14, 44]]⟩,
  ⟨[(2, 8)], 1, [29, 30], [[29, 30, 32]]⟩,
  ⟨[(4, 8)], 2, [31, 39], [[34, 35, 39], [30, 31, 35]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 39]]⟩,
  ⟨[(1, 10)], 2, [21, 23], [[22, 23, 38], [21, 22, 25]]⟩,
  ⟨[(6, 9)], 2, [15, 19], [[15, 17, 20], [19, 20, 23]]⟩,
  ⟨[(1, 9), (8, 10)], 2, [24, 27], [[24, 26, 28], [27, 28, 31]]⟩,
  ⟨[(2, 9), (3, 10)], 2, [7, 10], [[10, 11, 13], [7, 9, 11]]⟩,
  ⟨[(0, 5), (1, 5), (2, 9), (3, 10), (4, 7), (6, 8), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1227396233, 4756617, 17, 521, 17545, 136329, 69768329, 33, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [17], [], [15], [], [], [1], [], [0, 1], [], [], [12], [], [0, 1, 12, 13, 14, 15, 16, 22, 23, 25], [], [4], [], [], [4, 5], [], [7], [], [], [2], [], [], [2, 3], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 7, 8, 9, 10], [2, 3, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27], [4, 5, 6], [7, 8], [0, 1, 4, 5, 6, 12, 13, 14, 15, 16, 20, 21, 22, 23, 25], [14, 15], [0, 1, 13, 14, 15, 16], [25], [0, 1, 13], [0, 1, 13, 14, 15, 16, 23, 25], [0, 1, 12, 13, 14, 15, 16, 21, 22, 23, 25], [17, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1615


open D1615
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1615
namespace Bench.D1616
namespace D1616
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 14), (1, 20), (2, 3), (2, 14), (2, 15), (2, 18), (3, 4), (3, 18), (3, 19), (4, 5), (4, 12), (4, 19), (5, 6), (5, 12), (5, 13), (6, 7), (6, 13), (7, 8), (7, 13), (7, 16), (8, 9), (8, 16), (9, 10), (9, 15), (9, 16), (9, 17), (10, 11), (10, 17), (11, 17), (11, 20), (12, 13), (12, 16), (12, 19), (13, 16), (14, 15), (14, 17), (14, 20), (15, 16), (15, 17), (15, 18), (16, 18), (16, 19), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 33], [[1, 2, 33]]⟩,
  ⟨[], 1, [32, 46], [[32, 33, 46]]⟩,
  ⟨[(0, 2)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 2, [4, 39], [[4, 5, 40], [39, 40, 46]]⟩,
  ⟨[], 1, [38, 42], [[38, 39, 42]]⟩,
  ⟨[], 1, [27, 29], [[27, 29, 42]]⟩,
  ⟨[(4, 5)], 1, [28, 41], [[27, 28, 41]]⟩,
  ⟨[], 1, [43, 44], [[41, 43, 44]]⟩,
  ⟨[], 1, [45, 47], [[44, 45, 47]]⟩,
  ⟨[(6, 8)], 1, [8, 9], [[8, 9, 43]]⟩,
  ⟨[(6, 8)], 2, [6, 12], [[11, 12, 47], [6, 9, 11]]⟩,
  ⟨[(3, 8), (6, 9)], 2, [7], [[7, 8, 38]]⟩,
  ⟨[(1, 7), (4, 8)], 2, [26, 30], [[30, 31, 32], [26, 29, 31]]⟩,
  ⟨[(1, 8)], 1, [35, 36], [[35, 36, 45]]⟩,
  ⟨[(6, 8)], 2, [10, 14], [[14, 15, 36], [10, 12, 15]]⟩,
  ⟨[(2, 8), (4, 9)], 2, [3], [[3, 4, 7]]⟩,
  ⟨[(4, 8)], 1, [13, 17], [[13, 14, 17]]⟩,
  ⟨[(6, 8)], 2, [18, 37], [[17, 18, 34], [34, 35, 37]]⟩,
  ⟨[(5, 9)], 1, [24, 25], [[24, 25, 28]]⟩,
  ⟨[(5, 9)], 2, [21, 22], [[21, 23, 25], [22, 23, 37]]⟩,
  ⟨[(8, 9)], 2, [16, 19], [[19, 20, 22], [16, 18, 20]]⟩,
  ⟨[(1, 4), (2, 3), (4, 6), (5, 9), (6, 10), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17481, 271433, 17, 265, 8987721, 556344393, 521, 4169, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [25], [], [8], [], [], [], [16], [], [], [], [10], [], [7], [], [], [1], [], [0, 1], [], [], [2], [], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 15, 16, 17, 18, 19, 20], [2, 4], [], [], [13], [12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [5, 7], [0, 1, 3, 5, 6, 7], [9, 10], [0, 1, 3], [8, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22], [23, 25], [0, 1, 3, 5, 6, 7, 9, 10, 11, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21], [17], [0, 1, 3, 5, 6, 7, 9, 10, 11, 15, 16, 18], [0, 1, 3, 5, 6, 7, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [15, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1616


open D1616
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1616
namespace Bench.D1617
namespace D1617
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 14), (1, 20), (2, 3), (2, 13), (2, 14), (3, 4), (3, 12), (3, 13), (4, 5), (4, 12), (4, 15), (4, 17), (5, 6), (5, 15), (6, 7), (6, 15), (6, 16), (7, 8), (7, 16), (8, 9), (8, 16), (8, 19), (9, 10), (9, 17), (9, 18), (9, 19), (10, 11), (10, 18), (11, 18), (11, 20), (12, 13), (12, 17), (12, 18), (13, 14), (13, 18), (14, 18), (14, 20), (15, 16), (15, 17), (15, 19), (16, 19), (17, 18), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 33], [[1, 2, 33]]⟩,
  ⟨[], 1, [32, 47], [[32, 33, 47]]⟩,
  ⟨[], 1, [39, 40], [[39, 40, 47]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 40], [0, 2, 5]]⟩,
  ⟨[(0, 3)], 1, [37, 38], [[37, 38, 39]]⟩,
  ⟨[(0, 4)], 2, [3, 7], [[7, 8, 37], [3, 4, 8]]⟩,
  ⟨[(0, 4)], 1, [34, 36], [[34, 36, 38]]⟩,
  ⟨[], 1, [35, 45], [[35, 36, 45]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 45]]⟩,
  ⟨[(1, 6)], 2, [26, 30], [[30, 31, 32], [26, 28, 31]]⟩,
  ⟨[(5, 7)], 1, [13, 15], [[13, 15, 35]]⟩,
  ⟨[(4, 8)], 2, [9, 11], [[9, 10, 13], [10, 11, 34]]⟩,
  ⟨[(0, 7)], 2, [6], [[6, 7, 11]]⟩,
  ⟨[(4, 7)], 1, [14, 42], [[14, 15, 42]]⟩,
  ⟨[(1, 7)], 2, [29, 43], [[27, 29, 46], [42, 43, 46]]⟩,
  ⟨[], 1, [41, 44], [[41, 43, 44]]⟩,
  ⟨[(7, 8)], 2, [23, 24], [[24, 25, 44], [23, 25, 29]]⟩,
  ⟨[(7, 9)], 1, [19, 20], [[19, 20, 41]]⟩,
  ⟨[(1, 10)], 2, [12, 16], [[16, 17, 19], [12, 14, 17]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [18, 21], [[18, 20, 22], [21, 22, 24]]⟩,
  ⟨[(0, 2), (1, 3), (2, 4), (3, 4), (5, 7), (6, 9), (7, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1097, 137, 17, 16969, 1118793, 33353, 279253577, 35983945, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [24], [], [], [21], [], [], [11], [], [12], [], [], [], [3], [], [2, 3], [], [], [0], [], [0, 1], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [], [6], [], [16], [15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [11, 13], [12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 18], [20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22], [23, 24], [2, 3, 4], [10], [0, 1, 2, 3, 4, 5, 7], [0, 1, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17], [0, 1, 2, 3, 4, 5, 7, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1617


open D1617
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1617
noncomputable def D0422seed1_0 := weave 18 Bench.D0422.init Bench.D0423.init
noncomputable def D0422seed1_1 := weave 18 Bench.D0802.init Bench.D0803.init
noncomputable def D0422seed1_2 := weave 18 Bench.D0808.init Bench.D1615.init
noncomputable def D0422seed1_3 := weave 18 Bench.D1616.init Bench.D1617.init
noncomputable def D0422seed2_0 := weave 19 D0422seed1_0 D0422seed1_1
noncomputable def D0422seed2_1 := weave 19 D0422seed1_2 D0422seed1_3
noncomputable def D0422seed3_0 := weave 20 D0422seed2_0 D0422seed2_1
theorem D0422v0 : Verified Wide12x3.dims Wide12x3.wires D0422seed3_0 0 D0422seed3_0 := start _ _ _
theorem D0422ck11 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 11 D0422seed3_0 = true := by decide +kernel
theorem D0422v11 : Verified Wide12x3.dims Wide12x3.wires D0422seed3_0 11 (validMask Wide12x3.dims) := chunk_verified (n:=11) Wide12x3.good Wide12x3.perm D0422v0 D0422ck11
theorem D0422split3_0 : Full Wide12x2.dims Wide12x2.wires D0422seed2_0 11 ∧ Full Wide12x2.dims Wide12x2.wires D0422seed2_1 11 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0422v11
theorem D0422split2_0 : Full Wide12x1.dims Wide12x1.wires D0422seed1_0 11 ∧ Full Wide12x1.dims Wide12x1.wires D0422seed1_1 11 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0422split3_0.1
theorem D0422split2_1 : Full Wide12x1.dims Wide12x1.wires D0422seed1_2 11 ∧ Full Wide12x1.dims Wide12x1.wires D0422seed1_3 11 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0422split3_0.2
theorem D0422split1_0 : Full gs net Bench.D0422.init 11 ∧ Full gs net Bench.D0423.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0422split2_0.1
theorem D0422split1_1 : Full gs net Bench.D0802.init 11 ∧ Full gs net Bench.D0803.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0422split2_0.2
theorem D0422split1_2 : Full gs net Bench.D0808.init 11 ∧ Full gs net Bench.D1615.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0422split2_1.1
theorem D0422split1_3 : Full gs net Bench.D1616.init 11 ∧ Full gs net Bench.D1617.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0422split2_1.2
theorem Bench.D0422.result : Certified Bench.D0422.D0422.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0422.program_ok routing D0422split1_0.1
#print axioms Bench.D0422.result
theorem Bench.D0423.result : Certified Bench.D0423.D0423.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0423.program_ok routing D0422split1_0.2
#print axioms Bench.D0423.result
theorem Bench.D0802.result : Certified Bench.D0802.D0802.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0802.program_ok routing D0422split1_1.1
#print axioms Bench.D0802.result
theorem Bench.D0803.result : Certified Bench.D0803.D0803.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0803.program_ok routing D0422split1_1.2
#print axioms Bench.D0803.result
theorem Bench.D0808.result : Certified Bench.D0808.D0808.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0808.program_ok routing D0422split1_2.1
#print axioms Bench.D0808.result
theorem Bench.D1615.result : Certified Bench.D1615.D1615.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1615.program_ok routing D0422split1_2.2
#print axioms Bench.D1615.result
theorem Bench.D1616.result : Certified Bench.D1616.D1616.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1616.program_ok routing D0422split1_3.1
#print axioms Bench.D1616.result
theorem Bench.D1617.result : Certified Bench.D1617.D1617.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1617.program_ok routing D0422split1_3.2
#print axioms Bench.D1617.result
