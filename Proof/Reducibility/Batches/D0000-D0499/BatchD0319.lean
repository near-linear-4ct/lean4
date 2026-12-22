import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0319
namespace D0319
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 18), (3, 4), (3, 16), (3, 18), (4, 5), (4, 16), (5, 6), (5, 15), (5, 16), (6, 7), (6, 15), (7, 8), (7, 13), (7, 14), (7, 15), (8, 9), (8, 13), (9, 10), (9, 13), (9, 17), (10, 11), (10, 17), (11, 12), (11, 17), (11, 19), (12, 13), (12, 14), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (13, 17), (14, 15), (14, 16), (15, 16), (16, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [32, 35, 39], [[32, 35, 39]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 39]]⟩,
  ⟨[(2, 3)], 1, [22, 23], [[22, 23, 25]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 23]]⟩,
  ⟨[(0, 4)], 2, [20, 33], [[32, 33, 38], [19, 20, 38]]⟩,
  ⟨[(1, 5)], 1, [29, 30], [[29, 30, 35]]⟩,
  ⟨[(2, 5)], 2, [24, 27], [[27, 28, 30], [24, 26, 28]]⟩,
  ⟨[(1, 6)], 1, [34, 41], [[33, 34, 41]]⟩,
  ⟨[(4, 6)], 2, [21, 42], [[20, 21, 40], [40, 41, 42]]⟩,
  ⟨[(2, 7)], 1, [31, 37], [[29, 31, 37]]⟩,
  ⟨[(4, 7)], 2, [43, 44], [[36, 37, 44], [34, 36, 43]]⟩,
  ⟨[(4, 8)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(4, 7)], 2, [0, 4], [[4, 5, 44], [0, 2, 5]]⟩,
  ⟨[(4, 8)], 1, [9, 10], [[9, 10, 43]]⟩,
  ⟨[(4, 8)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(2, 9)], 1, [14, 15], [[14, 15, 42]]⟩,
  ⟨[(6, 10)], 2, [13, 16], [[13, 14, 17], [16, 17, 21]]⟩,
  ⟨[(4, 9), (6, 10)], 2, [8, 11], [[8, 9, 12], [11, 12, 15]]⟩,
  ⟨[(0, 7), (1, 8), (3, 9), (4, 10), (5, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[692398409, 600393, 1124681, 18761, 585, 71641417, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [9], [], [6], [], [], [5, 6], [], [0], [], [], [0, 1], [], [2], [], [], [], [2, 3], [], [22], [], [22, 23], [], [], [18], [], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [17, 18, 19, 22, 23, 24, 25], [17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [21], [22, 23, 24], [2, 3, 14], [0, 1, 2, 3, 4, 14, 15], [0, 1, 4], [5, 6, 7], [8, 9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0319


open D0319
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0319
namespace Bench.D0323
namespace D0323
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 15), (1, 2), (1, 15), (1, 16), (1, 19), (2, 3), (2, 16), (3, 4), (3, 12), (3, 16), (4, 5), (4, 12), (4, 14), (5, 6), (5, 14), (6, 7), (6, 13), (6, 14), (7, 8), (7, 13), (8, 9), (8, 13), (8, 17), (9, 10), (9, 17), (9, 18), (10, 11), (10, 18), (11, 15), (11, 18), (12, 13), (12, 14), (12, 16), (13, 14), (13, 16), (13, 17), (15, 18), (15, 19), (16, 17), (16, 19), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [5, 6, 41], [[5, 6, 41]]⟩,
  ⟨[(1, 2)], 1, [4, 39], [[4, 6, 39]]⟩,
  ⟨[], 1, [38, 44], [[38, 39, 44]]⟩,
  ⟨[(1, 3)], 2, [40, 42], [[40, 41, 43], [42, 43, 44]]⟩,
  ⟨[(1, 4)], 1, [30, 31], [[30, 31, 38]]⟩,
  ⟨[(4, 5)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(2, 4)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(1, 4)], 1, [26, 27], [[26, 27, 42]]⟩,
  ⟨[(4, 5)], 1, [22, 24], [[22, 24, 26]]⟩,
  ⟨[(3, 5)], 2, [23, 36], [[36, 37, 40], [23, 24, 37]]⟩,
  ⟨[(2, 5), (4, 6)], 2, [25, 28], [[25, 27, 29], [28, 29, 31]]⟩,
  ⟨[(4, 6)], 1, [32, 34], [[32, 34, 36]]⟩,
  ⟨[(6, 7)], 1, [33, 35], [[32, 33, 35]]⟩,
  ⟨[(6, 8)], 1, [10, 11], [[10, 11, 34]]⟩,
  ⟨[(7, 9)], 2, [9, 14], [[13, 14, 33], [9, 10, 13]]⟩,
  ⟨[(0, 8), (7, 9)], 2, [3, 7], [[3, 5, 8], [7, 8, 11]]⟩,
  ⟨[(6, 9)], 1, [18, 19], [[18, 19, 35]]⟩,
  ⟨[(7, 9)], 2, [12, 15], [[15, 16, 19], [12, 14, 16]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [17, 20], [[17, 18, 21], [20, 21, 23]]⟩,
  ⟨[(0, 1), (1, 8), (2, 6), (3, 8), (4, 6), (5, 7), (6, 9), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1161, 299657, 17033, 4, 33, 17994377, 139629193, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [18], [], [], [], [5], [], [], [5, 6], [], [8], [], [], [3], [], [], [2, 3], [], [0], [], [0, 1], [], [], [16], [], [], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25], [12, 13], [2, 3, 4, 7, 8, 10], [7, 8], [5, 6, 9], [2, 3, 4], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25], [18, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15], [25], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 21, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 21, 22, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0323


open D0323
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0323
namespace Bench.D0324
namespace D0324
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 17), (3, 4), (3, 12), (3, 14), (3, 17), (4, 5), (4, 12), (5, 6), (5, 12), (5, 15), (6, 7), (6, 15), (7, 8), (7, 13), (7, 15), (8, 9), (8, 13), (9, 10), (9, 13), (9, 16), (9, 18), (10, 11), (10, 16), (11, 16), (11, 19), (12, 14), (12, 15), (12, 16), (12, 18), (13, 15), (13, 18), (14, 16), (14, 17), (14, 19), (15, 18), (16, 18), (16, 19), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 43], [[30, 31, 43]]⟩,
  ⟨[], 1, [38, 40], [[38, 40, 43]]⟩,
  ⟨[(0, 3)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 3)], 2, [4, 39], [[4, 5, 44], [39, 40, 44]]⟩,
  ⟨[(3, 4)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(3, 4)], 2, [6, 10], [[6, 7, 11], [10, 11, 39]]⟩,
  ⟨[(1, 5)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[], 1, [24, 26], [[24, 26, 29]]⟩,
  ⟨[], 1, [27, 42], [[26, 27, 42]]⟩,
  ⟨[(2, 7)], 2, [32, 35], [[34, 35, 42], [32, 34, 38]]⟩,
  ⟨[(1, 8)], 2, [9], [[9, 10, 32]]⟩,
  ⟨[(2, 7)], 1, [25, 37], [[25, 27, 37]]⟩,
  ⟨[(1, 7)], 2, [33, 36], [[36, 37, 41], [33, 35, 41]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 36]]⟩,
  ⟨[(1, 9)], 2, [19, 22], [[19, 20, 23], [22, 23, 25]]⟩,
  ⟨[(7, 9)], 1, [15, 16], [[15, 16, 33]]⟩,
  ⟨[(2, 10)], 2, [8, 12], [[8, 9, 13], [12, 13, 15]]⟩,
  ⟨[(1, 9), (2, 10)], 2, [14, 17], [[14, 16, 18], [17, 18, 21]]⟩,
  ⟨[(1, 3), (2, 4), (5, 9), (6, 10), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 1200457, 1097, 69961, 71979337, 17, 139088201, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [22], [], [19], [], [], [], [17, 19], [], [2], [], [2, 3], [], [], [0], [], [], [0, 1], [], [5], [], [5, 6], [], [], [], [15], [15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [11], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 7], [5, 6, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [17, 18, 19], [17, 18, 19, 20, 21, 22], [0, 1, 5, 6, 7, 8, 10], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23], [20, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0324


open D0324
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0324
namespace Bench.D0325
namespace D0325
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 15), (1, 17), (1, 19), (2, 3), (2, 14), (2, 17), (3, 4), (3, 14), (4, 5), (4, 13), (4, 14), (5, 6), (5, 12), (5, 13), (6, 7), (6, 12), (7, 8), (7, 12), (7, 18), (8, 9), (8, 18), (9, 10), (9, 16), (9, 18), (10, 11), (10, 16), (11, 16), (11, 19), (12, 13), (12, 17), (12, 18), (13, 14), (13, 17), (14, 17), (15, 16), (15, 17), (15, 18), (15, 19), (16, 18), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 43], [[30, 31, 43]]⟩,
  ⟨[], 1, [38, 41], [[38, 41, 43]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[0, 2, 6], [4, 6, 41]]⟩,
  ⟨[], 1, [5, 39], [[4, 5, 39]]⟩,
  ⟨[(0, 3)], 2, [42, 44], [[39, 40, 44], [38, 40, 42]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 44]]⟩,
  ⟨[(4, 5)], 1, [32, 36], [[32, 33, 36]]⟩,
  ⟨[], 1, [35, 37], [[35, 36, 37]]⟩,
  ⟨[(0, 6)], 2, [3, 8], [[8, 9, 37], [3, 5, 9]]⟩,
  ⟨[], 1, [7, 11], [[7, 8, 11]]⟩,
  ⟨[(0, 7)], 2, [10, 13], [[10, 11, 14], [13, 14, 35]]⟩,
  ⟨[(3, 8)], 1, [26, 27], [[26, 27, 42]]⟩,
  ⟨[(1, 9)], 2, [25, 28], [[25, 26, 29], [28, 29, 30]]⟩,
  ⟨[(3, 8), (5, 9)], 2, [12, 16], [[12, 13, 17], [16, 17, 32]]⟩,
  ⟨[(4, 9)], 1, [21, 22], [[21, 22, 34]]⟩,
  ⟨[(1, 9)], 2, [20, 23], [[23, 24, 27], [20, 22, 24]]⟩,
  ⟨[(1, 9), (4, 10)], 2, [15, 18], [[18, 19, 21], [15, 16, 19]]⟩,
  ⟨[(0, 2), (1, 6), (3, 7), (4, 8), (5, 9), (6, 10), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[70793, 9353, 265, 17, 76846217, 33, 4494473, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [], [21], [], [], [14], [], [12], [], [], [10, 12], [], [], [5], [], [1], [], [0, 1], [], [], [3], [], [], [2, 3], [], [7], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [5, 6], [5, 6, 10, 11, 12, 13, 14, 15, 16], [0, 1, 4], [10, 11, 12], [10, 11, 12, 13, 14, 15], [13, 14], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [20], [0, 1, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20], [21, 22], [2, 3, 9], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0325


open D0325
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0325
namespace Bench.D0326
namespace D0326
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 14), (1, 19), (2, 3), (2, 14), (2, 15), (3, 4), (3, 15), (4, 5), (4, 13), (4, 15), (4, 18), (5, 6), (5, 18), (6, 7), (6, 17), (6, 18), (7, 8), (7, 12), (7, 17), (8, 9), (8, 12), (9, 10), (9, 12), (9, 16), (10, 11), (10, 16), (11, 16), (11, 19), (12, 13), (12, 14), (12, 16), (12, 17), (13, 14), (13, 15), (13, 17), (13, 18), (14, 15), (14, 16), (14, 19), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 41], [[33, 34, 41]]⟩,
  ⟨[(0, 2)], 1, [32, 36], [[32, 33, 36]]⟩,
  ⟨[], 1, [37, 40], [[36, 37, 40]]⟩,
  ⟨[(0, 4)], 1, [42, 43], [[41, 42, 43]]⟩,
  ⟨[(0, 5)], 1, [7, 8], [[7, 8, 40]]⟩,
  ⟨[(4, 6)], 2, [3, 5], [[3, 4, 7], [4, 5, 42]]⟩,
  ⟨[(4, 6)], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[(3, 6)], 2, [9, 12], [[9, 10, 13], [12, 13, 37]]⟩,
  ⟨[(4, 7)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(0, 7)], 2, [30], [[30, 31, 43]]⟩,
  ⟨[(2, 7)], 1, [35, 38], [[32, 35, 38]]⟩,
  ⟨[(4, 7)], 2, [14, 44], [[12, 14, 39], [38, 39, 44]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 44]]⟩,
  ⟨[(7, 8)], 2, [11, 15], [[11, 14, 16], [15, 16, 19]]⟩,
  ⟨[(4, 8), (7, 9)], 2, [17, 21], [[21, 22, 35], [17, 18, 22]]⟩,
  ⟨[(1, 9)], 1, [26, 27], [[26, 27, 34]]⟩,
  ⟨[(1, 10)], 2, [20, 23], [[23, 24, 26], [20, 21, 24]]⟩,
  ⟨[(1, 9), (2, 10)], 2, [25, 28], [[28, 29, 30], [25, 27, 29]]⟩,
  ⟨[(1, 5), (2, 3), (3, 6), (5, 7), (6, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2263625, 4681, 17, 265, 143821385, 297545, 16969, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [15], [], [19], [], [], [18], [], [], [16, 18], [], [], [7], [], [], [7, 8], [], [], [6], [], [3], [], [2, 3], [], [], [1], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [5, 6, 7, 8, 9, 10, 11, 12], [5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 21, 23, 24], [2, 3, 4], [5, 6], [16, 17, 18, 19, 21, 23], [16, 17, 18], [7, 8, 9, 10, 11], [10], [19, 21], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 21, 23, 24, 25], [15, 20], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [7, 8, 9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0326


open D0326
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0326
namespace Bench.D0327
namespace D0327
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 16), (2, 18), (3, 4), (3, 13), (3, 16), (4, 5), (4, 13), (4, 14), (5, 6), (5, 14), (6, 7), (6, 12), (6, 14), (7, 8), (7, 12), (8, 9), (8, 12), (8, 15), (9, 10), (9, 15), (10, 11), (10, 15), (10, 17), (11, 17), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (13, 14), (13, 16), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [6, 7, 11], [[6, 7, 11]]⟩,
  ⟨[], 1, [10, 37], [[10, 11, 37]]⟩,
  ⟨[], 1, [32, 35], [[32, 35, 37]]⟩,
  ⟨[], 1, [34, 38], [[34, 35, 38]]⟩,
  ⟨[(1, 5)], 1, [8, 41], [[7, 8, 41]]⟩,
  ⟨[(1, 5)], 2, [39, 42], [[38, 39, 40], [40, 41, 42]]⟩,
  ⟨[], 1, [43, 44], [[42, 43, 44]]⟩,
  ⟨[(6, 7)], 1, [30, 31], [[30, 31, 43]]⟩,
  ⟨[(5, 8)], 2, [27, 28], [[27, 29, 30], [28, 29, 39]]⟩,
  ⟨[(5, 8)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(6, 7)], 2, [0, 4], [[0, 2, 5], [4, 5, 44]]⟩,
  ⟨[(1, 7)], 2, [3], [[3, 4, 8]]⟩,
  ⟨[(2, 7)], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[(3, 7)], 2, [14, 33], [[32, 33, 36], [13, 14, 36]]⟩,
  ⟨[(4, 8)], 1, [23, 24], [[23, 24, 34]]⟩,
  ⟨[(5, 8)], 2, [22, 25], [[22, 24, 26], [25, 26, 28]]⟩,
  ⟨[(5, 9)], 1, [20, 21], [[20, 21, 23]]⟩,
  ⟨[(4, 9)], 2, [17, 19], [[18, 19, 33], [17, 18, 21]]⟩,
  ⟨[(7, 9)], 2, [12, 15], [[15, 16, 19], [12, 14, 16]]⟩,
  ⟨[(0, 1), (1, 2), (4, 9), (5, 10), (6, 7), (7, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[299593, 1097, 16969, 17994313, 137, 575836745, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [12], [], [], [11], [], [], [25], [], [10], [], [], [1], [], [], [0, 1], [], [3], [], [3, 4], [], [], [5], [], [5, 6], [], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 8, 9, 10], [0, 1, 2], [3, 4, 7], [0, 1, 2, 8, 9, 10, 23, 24, 25], [9, 10], [24, 25], [0, 1, 2, 3, 4, 7, 8, 9, 10, 22, 23, 24, 25], [5, 6, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 19, 22, 23, 24, 25], [11, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 20, 21, 22, 23, 24, 25], [12, 13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0327


open D0327
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0327
namespace Bench.D0328
namespace D0328
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 17), (1, 19), (2, 3), (2, 16), (2, 18), (2, 19), (3, 4), (3, 12), (3, 18), (4, 5), (4, 12), (5, 6), (5, 12), (5, 13), (6, 7), (6, 13), (7, 8), (7, 13), (7, 14), (8, 9), (8, 14), (9, 10), (9, 14), (9, 15), (10, 11), (10, 15), (11, 15), (11, 17), (12, 13), (12, 18), (13, 14), (13, 18), (14, 15), (14, 16), (14, 18), (15, 16), (15, 17), (15, 19), (16, 18), (16, 19), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 40], [[30, 31, 40]]⟩,
  ⟨[(0, 2)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(0, 2)], 2, [5, 41], [[4, 5, 44], [40, 41, 44]]⟩,
  ⟨[], 1, [39, 43], [[39, 41, 43]]⟩,
  ⟨[(2, 3)], 2, [3, 7], [[7, 9, 43], [3, 5, 9]]⟩,
  ⟨[(2, 4)], 1, [36, 37], [[36, 37, 39]]⟩,
  ⟨[(2, 4)], 2, [8, 38], [[37, 38, 42], [7, 8, 42]]⟩,
  ⟨[(1, 5)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[(2, 5)], 2, [25, 26], [[25, 27, 29], [26, 27, 36]]⟩,
  ⟨[(1, 6)], 1, [34, 35], [[34, 35, 38]]⟩,
  ⟨[(1, 7)], 1, [23, 24], [[23, 24, 26]]⟩,
  ⟨[(6, 7)], 2, [20, 21], [[21, 22, 34], [20, 22, 24]]⟩,
  ⟨[(1, 8)], 1, [32, 33], [[32, 33, 35]]⟩,
  ⟨[(4, 8)], 2, [6, 11], [[11, 12, 33], [6, 8, 12]]⟩,
  ⟨[], 1, [10, 14], [[10, 11, 14]]⟩,
  ⟨[(4, 9)], 2, [13, 17], [[13, 14, 16], [16, 17, 32]]⟩,
  ⟨[(1, 9)], 2, [15, 18], [[15, 17, 19], [18, 19, 21]]⟩,
  ⟨[(1, 3), (2, 8), (3, 4), (5, 9), (6, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2121, 140361, 4498505, 143959113, 137, 4, 265, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [23], [], [], [], [], [19], [], [], [6], [], [4], [], [2, 4], [], [], [0], [], [0, 1], [], [], [9], [], [9, 10], [], [], [12], [12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [2, 3, 4], [5, 6], [0, 1, 8], [2, 3, 4, 5, 6, 7], [9, 10, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20], [16], [18, 19], [21, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0328


open D0328
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0328
namespace Bench.D0330
namespace D0330
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 15), (2, 17), (3, 4), (3, 15), (3, 16), (4, 5), (4, 16), (5, 6), (5, 14), (5, 16), (6, 7), (6, 14), (7, 8), (7, 12), (7, 14), (8, 9), (8, 12), (9, 10), (9, 12), (9, 13), (10, 11), (10, 13), (10, 18), (11, 18), (11, 19), (12, 13), (12, 14), (13, 14), (13, 16), (13, 18), (14, 16), (15, 16), (15, 17), (15, 18), (16, 18), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [42, 43, 44], [[42, 43, 44]]⟩,
  ⟨[(1, 2)], 1, [4, 5], [[4, 5, 43]]⟩,
  ⟨[(0, 3)], 1, [39, 40], [[39, 40, 42]]⟩,
  ⟨[(2, 4)], 2, [3, 7], [[7, 8, 39], [3, 4, 8]]⟩,
  ⟨[(1, 4)], 1, [30, 31], [[30, 31, 44]]⟩,
  ⟨[(4, 5)], 1, [27, 29], [[27, 29, 30]]⟩,
  ⟨[], 1, [28, 36], [[28, 29, 36]]⟩,
  ⟨[(2, 6)], 2, [35, 38], [[38, 40, 41], [35, 36, 41]]⟩,
  ⟨[(4, 7)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(0, 6)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 6)], 1, [24, 26], [[24, 26, 28]]⟩,
  ⟨[], 1, [25, 32], [[25, 26, 32]]⟩,
  ⟨[(0, 7)], 2, [33, 37], [[32, 33, 34], [34, 35, 37]]⟩,
  ⟨[(1, 7), (4, 8)], 2, [6, 11], [[6, 7, 10], [10, 11, 38]]⟩,
  ⟨[(1, 8)], 1, [20, 21], [[20, 21, 33]]⟩,
  ⟨[(0, 9)], 2, [19, 22], [[19, 20, 23], [22, 23, 25]]⟩,
  ⟨[(0, 9)], 1, [17, 18], [[17, 18, 21]]⟩,
  ⟨[(4, 9)], 2, [14, 16], [[15, 16, 37], [14, 15, 18]]⟩,
  ⟨[(1, 9)], 2, [9, 12], [[12, 13, 16], [9, 11, 13]]⟩,
  ⟨[(0, 2), (1, 3), (2, 7), (3, 9), (4, 10), (5, 9), (6, 10), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1200713, 71979593, 37449, 137, 2121, 17, 558518857, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [14], [], [], [22], [], [8], [], [], [1], [], [], [0, 1], [], [3], [], [], [3, 4], [], [5], [], [5, 6], [], [], [13], [], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [5, 6, 12], [3, 4, 7], [3, 4, 5, 6, 7, 10, 12], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12], [13, 18], [0, 1, 2], [8, 9], [21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 21, 22, 23], [14, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0330


open D0330
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0330
noncomputable def D0319seed1_0 := weave 18 Bench.D0319.init Bench.D0323.init
noncomputable def D0319seed1_1 := weave 18 Bench.D0324.init Bench.D0325.init
noncomputable def D0319seed1_2 := weave 18 Bench.D0326.init Bench.D0327.init
noncomputable def D0319seed1_3 := weave 18 Bench.D0328.init Bench.D0330.init
noncomputable def D0319seed2_0 := weave 19 D0319seed1_0 D0319seed1_1
noncomputable def D0319seed2_1 := weave 19 D0319seed1_2 D0319seed1_3
noncomputable def D0319seed3_0 := weave 20 D0319seed2_0 D0319seed2_1
theorem D0319v0 : Verified Wide12x3.dims Wide12x3.wires D0319seed3_0 0 D0319seed3_0 := start _ _ _
theorem D0319ck11 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 11 D0319seed3_0 = true := by decide +kernel
theorem D0319v11 : Verified Wide12x3.dims Wide12x3.wires D0319seed3_0 11 (validMask Wide12x3.dims) := chunk_verified (n:=11) Wide12x3.good Wide12x3.perm D0319v0 D0319ck11
theorem D0319split3_0 : Full Wide12x2.dims Wide12x2.wires D0319seed2_0 11 ∧ Full Wide12x2.dims Wide12x2.wires D0319seed2_1 11 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0319v11
theorem D0319split2_0 : Full Wide12x1.dims Wide12x1.wires D0319seed1_0 11 ∧ Full Wide12x1.dims Wide12x1.wires D0319seed1_1 11 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0319split3_0.1
theorem D0319split2_1 : Full Wide12x1.dims Wide12x1.wires D0319seed1_2 11 ∧ Full Wide12x1.dims Wide12x1.wires D0319seed1_3 11 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0319split3_0.2
theorem D0319split1_0 : Full gs net Bench.D0319.init 11 ∧ Full gs net Bench.D0323.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0319split2_0.1
theorem D0319split1_1 : Full gs net Bench.D0324.init 11 ∧ Full gs net Bench.D0325.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0319split2_0.2
theorem D0319split1_2 : Full gs net Bench.D0326.init 11 ∧ Full gs net Bench.D0327.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0319split2_1.1
theorem D0319split1_3 : Full gs net Bench.D0328.init 11 ∧ Full gs net Bench.D0330.init 11 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0319split2_1.2
theorem Bench.D0319.result : Certified Bench.D0319.D0319.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0319.program_ok routing D0319split1_0.1
#print axioms Bench.D0319.result
theorem Bench.D0323.result : Certified Bench.D0323.D0323.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0323.program_ok routing D0319split1_0.2
#print axioms Bench.D0323.result
theorem Bench.D0324.result : Certified Bench.D0324.D0324.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0324.program_ok routing D0319split1_1.1
#print axioms Bench.D0324.result
theorem Bench.D0325.result : Certified Bench.D0325.D0325.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0325.program_ok routing D0319split1_1.2
#print axioms Bench.D0325.result
theorem Bench.D0326.result : Certified Bench.D0326.D0326.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0326.program_ok routing D0319split1_2.1
#print axioms Bench.D0326.result
theorem Bench.D0327.result : Certified Bench.D0327.D0327.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0327.program_ok routing D0319split1_2.2
#print axioms Bench.D0327.result
theorem Bench.D0328.result : Certified Bench.D0328.D0328.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0328.program_ok routing D0319split1_3.1
#print axioms Bench.D0328.result
theorem Bench.D0330.result : Certified Bench.D0330.D0330.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0330.program_ok routing D0319split1_3.2
#print axioms Bench.D0330.result
