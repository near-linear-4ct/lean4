import Wide11x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D0078
namespace D0078
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 15), (2, 16), (3, 4), (3, 15), (4, 5), (4, 15), (4, 17), (5, 6), (5, 11), (5, 13), (5, 17), (6, 7), (6, 13), (7, 8), (7, 12), (7, 13), (8, 9), (8, 12), (9, 10), (9, 12), (9, 14), (10, 11), (10, 14), (10, 18), (11, 13), (11, 14), (11, 16), (11, 17), (11, 18), (12, 13), (12, 14), (13, 14), (15, 16), (15, 17), (16, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 30], [[1, 2, 30]]⟩,
  ⟨[], 1, [28, 35], [[28, 30, 35]]⟩,
  ⟨[], 1, [33, 42], [[33, 35, 42]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[0, 2, 5], [4, 5, 42]]⟩,
  ⟨[(0, 3)], 1, [34, 41], [[33, 34, 41]]⟩,
  ⟨[(3, 4)], 1, [15, 17], [[15, 17, 34]]⟩,
  ⟨[(1, 5)], 1, [29, 32], [[28, 29, 32]]⟩,
  ⟨[(4, 5)], 2, [16, 38], [[15, 16, 31], [31, 32, 38]]⟩,
  ⟨[(3, 6)], 1, [39, 40], [[39, 40, 41]]⟩,
  ⟨[(1, 6)], 2, [11, 12], [[12, 13, 40], [11, 13, 17]]⟩,
  ⟨[(0, 6), (1, 7)], 2, [3, 7], [[3, 4, 8], [7, 8, 39]]⟩,
  ⟨[(1, 6)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(3, 7)], 1, [36, 37], [[36, 37, 38]]⟩,
  ⟨[(4, 7)], 2, [25, 26], [[26, 27, 37], [25, 27, 29]]⟩,
  ⟨[(4, 8)], 1, [21, 22], [[21, 22, 36]]⟩,
  ⟨[(4, 9)], 2, [20, 23], [[20, 21, 24], [23, 24, 26]]⟩,
  ⟨[(4, 8), (5, 9)], 2, [14, 18], [[18, 19, 22], [14, 16, 19]]⟩,
  ⟨[(0, 2), (2, 6), (4, 6), (5, 8), (6, 9), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[35401, 2378313, 68169, 143936073, 137, 17, 8777, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [20], [], [], [10], [], [9], [], [8, 9], [], [], [], [], [13], [], [1], [], [], [0, 1], [], [2], [], [2, 3], [], [0, 1, 2, 3, 4, 5, 6, 7, 15, 16, 17], [6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [15], [0, 1, 2, 3, 4, 5, 7, 15, 16], [8, 9, 10, 11, 12, 13, 14, 18, 19], [13, 18], [8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22], [0, 1, 4], [2, 3, 5], [0, 1, 2, 3, 4, 5, 7], [10, 11], [8, 9, 12], [8, 9, 10, 11, 12, 14], [20, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0078


open D0078
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0078
namespace Bench.D0079
namespace D0079
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 15), (1, 18), (2, 3), (2, 15), (2, 16), (3, 4), (3, 16), (4, 5), (4, 11), (4, 14), (4, 16), (5, 6), (5, 14), (6, 7), (6, 13), (6, 14), (7, 8), (7, 13), (8, 9), (8, 12), (8, 13), (9, 10), (9, 11), (9, 12), (9, 17), (10, 17), (10, 18), (11, 12), (11, 14), (11, 15), (11, 16), (11, 17), (12, 13), (12, 14), (13, 14), (15, 16), (15, 17), (15, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [7, 8, 39], [[7, 8, 39]]⟩,
  ⟨[(1, 2)], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[], 1, [9, 14], [[9, 10, 14]]⟩,
  ⟨[(1, 3)], 2, [12, 33], [[33, 34, 39], [12, 14, 34]]⟩,
  ⟨[(0, 4)], 1, [3, 4], [[3, 4, 7]]⟩,
  ⟨[], 1, [5, 41], [[4, 5, 41]]⟩,
  ⟨[(0, 5)], 2, [35, 42], [[40, 41, 42], [33, 35, 40]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 42]]⟩,
  ⟨[(5, 7)], 2, [25, 26], [[26, 28, 35], [25, 28, 29]]⟩,
  ⟨[], 1, [27, 31], [[26, 27, 31]]⟩,
  ⟨[(3, 7)], 2, [13, 37], [[12, 13, 32], [31, 32, 37]]⟩,
  ⟨[(5, 8)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(0, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(5, 7)], 1, [36, 38], [[36, 37, 38]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 38]]⟩,
  ⟨[(0, 8)], 2, [11, 15], [[11, 13, 16], [15, 16, 19]]⟩,
  ⟨[(3, 8), (7, 9)], 2, [22, 24], [[22, 23, 27], [23, 24, 36]]⟩,
  ⟨[(0, 8)], 2, [17, 20], [[17, 18, 21], [20, 21, 24]]⟩,
  ⟨[(0, 5), (1, 4), (3, 4), (5, 7), (6, 8), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 9603657, 297545, 8777, 17, 265, 273844809, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [8], [], [19], [], [], [23], [], [], [], [22, 23], [], [4], [], [], [4, 5], [], [0], [], [], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12], [2], [], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 3, 4, 5, 6, 7, 10, 11], [10], [19, 20, 21, 22, 23, 24], [21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13], [0, 1, 3], [0, 1, 3, 4, 5, 6, 7], [4, 5, 6], [19, 24], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 17, 19, 20, 21, 22, 23, 24], [8, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0079


open D0079
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0079
namespace Bench.D0084
namespace D0084
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 11), (1, 2), (1, 11), (1, 15), (2, 3), (2, 14), (2, 15), (3, 4), (3, 14), (4, 5), (4, 13), (4, 14), (5, 6), (5, 13), (5, 16), (5, 17), (6, 7), (6, 17), (6, 18), (7, 8), (7, 18), (8, 9), (8, 18), (8, 19), (9, 10), (9, 12), (9, 16), (9, 19), (10, 11), (10, 12), (11, 12), (11, 13), (11, 15), (12, 13), (12, 16), (13, 14), (13, 15), (13, 16), (14, 15), (16, 17), (16, 19), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 5, 34], [[4, 5, 34]]⟩,
  ⟨[(1, 2)], 1, [3, 8], [[3, 5, 8]]⟩,
  ⟨[], 1, [7, 40], [[7, 8, 40]]⟩,
  ⟨[(1, 3)], 2, [33, 37], [[33, 34, 38], [37, 38, 40]]⟩,
  ⟨[(3, 4)], 1, [32, 35], [[32, 33, 35]]⟩,
  ⟨[(4, 5)], 1, [30, 31], [[30, 31, 32]]⟩,
  ⟨[(5, 6)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(0, 5)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(0, 5)], 1, [26, 27], [[26, 27, 31]]⟩,
  ⟨[(4, 5)], 2, [28, 39], [[35, 36, 39], [27, 28, 36]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 39]]⟩,
  ⟨[(3, 7)], 2, [11, 13], [[11, 12, 15], [12, 13, 37]]⟩,
  ⟨[(1, 6)], 2, [6, 9], [[9, 10, 13], [6, 7, 10]]⟩,
  ⟨[(3, 7)], 1, [17, 41], [[16, 17, 41]]⟩,
  ⟨[(5, 7)], 2, [29, 44], [[41, 42, 44], [28, 29, 42]]⟩,
  ⟨[], 1, [43, 45], [[43, 44, 45]]⟩,
  ⟨[(5, 9)], 2, [14, 20], [[14, 17, 19], [19, 20, 43]]⟩,
  ⟨[(5, 8), (7, 9)], 2, [23, 24], [[24, 25, 45], [23, 25, 29]]⟩,
  ⟨[(7, 8)], 2, [18, 21], [[21, 22, 24], [18, 20, 22]]⟩,
  ⟨[(1, 2), (2, 6), (4, 6), (6, 8), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 144984649, 4681, 137, 33, 68169, 133705, 1067593, 35932745],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [18], [], [], [], [25], [], [11], [], [], [10, 11], [], [12], [], [], [], [4], [], [], [1], [], [0, 1], [], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 22, 23, 24, 25, 26], [10, 11, 13, 18, 22, 23, 24, 25, 26], [18, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16], [10, 11, 13], [10, 11, 13, 23, 24, 25], [12, 14], [24, 25], [9], [0, 1, 2, 4, 5, 6, 7, 9], [4, 5], [0, 1, 2, 4, 5, 6], [0, 1, 2]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0084


open D0084
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0084
namespace Bench.D0085
namespace D0085
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 12), (1, 18), (2, 3), (2, 12), (2, 14), (3, 4), (3, 11), (3, 14), (4, 5), (4, 11), (5, 6), (5, 11), (5, 13), (6, 7), (6, 13), (6, 15), (6, 16), (7, 8), (7, 15), (7, 19), (8, 9), (8, 19), (9, 10), (9, 17), (9, 19), (10, 16), (10, 17), (10, 18), (11, 13), (11, 14), (12, 13), (12, 14), (12, 18), (13, 14), (13, 16), (13, 18), (15, 16), (15, 17), (15, 19), (16, 17), (16, 18), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [29, 44], [[29, 31, 44]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 44]]⟩,
  ⟨[], 1, [34, 36], [[34, 36, 39]]⟩,
  ⟨[(0, 3)], 2, [0, 4], [[0, 2, 5], [4, 5, 36]]⟩,
  ⟨[(2, 4)], 1, [18, 20], [[18, 20, 38]]⟩,
  ⟨[], 1, [19, 40], [[19, 20, 40]]⟩,
  ⟨[(1, 5)], 2, [30, 41], [[40, 41, 43], [29, 30, 43]]⟩,
  ⟨[(0, 6)], 1, [35, 37], [[34, 35, 37]]⟩,
  ⟨[(2, 7)], 2, [3, 8], [[7, 8, 35], [3, 4, 7]]⟩,
  ⟨[(0, 7)], 1, [42, 45], [[41, 42, 45]]⟩,
  ⟨[(5, 7)], 2, [26, 28], [[26, 27, 30], [27, 28, 45]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 28]]⟩,
  ⟨[(5, 8)], 2, [21, 22], [[21, 23, 25], [22, 23, 42]]⟩,
  ⟨[(1, 8)], 2, [17], [[17, 19, 22]]⟩,
  ⟨[(0, 8)], 1, [6, 11], [[6, 8, 11]]⟩,
  ⟨[(2, 8)], 2, [10, 32], [[32, 33, 37], [10, 11, 33]]⟩,
  ⟨[(4, 8)], 2, [14, 15], [[14, 16, 18], [15, 16, 32]]⟩,
  ⟨[(4, 8)], 2, [9, 12], [[12, 13, 15], [9, 10, 13]]⟩,
  ⟨[(0, 3), (1, 6), (3, 8), (4, 9), (5, 9), (6, 8), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1097, 17, 70217, 265, 545353, 1069641, 153244233, 4, 8540745],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [21], [], [15], [], [], [], [6], [], [1], [], [0, 1], [], [], [2], [], [], [], [7], [], [], [8], [], [], [8, 10], [7, 8, 9, 10, 11, 12, 13, 17, 18, 19], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 3], [5, 6], [0, 1, 3, 4, 5, 6, 14, 15, 16], [14, 15], [21, 22], [0, 1, 3, 4, 5, 6], [2, 20], [0, 1, 3, 4, 5, 6, 14, 15, 16, 21, 22, 23], [19], [7, 8, 9, 10, 12, 13], [7, 9], [7, 8, 9, 10, 12, 13, 17, 19], [0, 1, 2, 3, 4, 5, 6, 14, 15, 16, 20, 21, 22, 23, 24], [8, 10, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0085


open D0085
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0085
namespace Bench.D0094
namespace D0094
noncomputable def patch : Patch := ⟨11, 7, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 15), (1, 17), (2, 3), (2, 12), (2, 15), (3, 4), (3, 12), (4, 5), (4, 12), (4, 16), (5, 6), (5, 13), (5, 16), (6, 7), (6, 13), (7, 8), (7, 13), (7, 14), (8, 9), (8, 14), (9, 10), (9, 11), (9, 14), (10, 11), (10, 17), (11, 13), (11, 14), (11, 15), (11, 16), (11, 17), (12, 15), (12, 16), (13, 14), (13, 16), (15, 16), (15, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [9, 10, 12], [[9, 10, 12]]⟩,
  ⟨[(1, 2)], 1, [6, 7], [[6, 7, 10]]⟩,
  ⟨[(1, 3)], 1, [13, 35], [[12, 13, 35]]⟩,
  ⟨[(1, 3)], 2, [8, 38], [[34, 35, 38], [7, 8, 34]]⟩,
  ⟨[(3, 4)], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[], 1, [5, 39], [[4, 5, 39]]⟩,
  ⟨[(3, 5)], 2, [32, 33], [[31, 33, 39], [31, 32, 38]]⟩,
  ⟨[(1, 6)], 1, [11, 16], [[11, 13, 16]]⟩,
  ⟨[(5, 6)], 2, [15, 29], [[29, 32, 37], [15, 16, 37]]⟩,
  ⟨[(1, 7)], 1, [27, 28], [[27, 28, 33]]⟩,
  ⟨[], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(3, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(3, 7)], 1, [24, 25], [[24, 25, 27]]⟩,
  ⟨[(1, 7)], 2, [26, 36], [[25, 26, 30], [29, 30, 36]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 36]]⟩,
  ⟨[(6, 9)], 2, [14, 17], [[17, 18, 20], [14, 15, 18]]⟩,
  ⟨[(6, 8), (7, 9)], 2, [19, 22], [[19, 21, 23], [22, 23, 26]]⟩,
  ⟨[(0, 3), (1, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[38423113, 137, 35401, 2247241, 17, 8777, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [], [], [], [8], [], [], [17], [], [21], [], [21, 22], [], [], [], [13], [], [3], [], [2, 3], [], [], [0], [], [], [0, 1], [7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6], [0, 1, 5], [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [17, 19], [20, 21, 22], [2, 3, 4], [12, 13], [17, 18, 19, 20, 21, 22], [8, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0094


open D0094
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0094
namespace Bench.D0104
namespace D0104
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 12), (1, 18), (2, 3), (2, 12), (2, 13), (3, 4), (3, 13), (3, 14), (4, 5), (4, 14), (5, 6), (5, 14), (5, 15), (5, 17), (6, 7), (6, 17), (7, 8), (7, 16), (7, 17), (8, 9), (8, 11), (8, 16), (9, 10), (9, 11), (10, 11), (10, 18), (11, 16), (11, 18), (12, 13), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 15), (14, 15), (15, 17), (16, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [9, 11, 13], [[9, 11, 13]]⟩,
  ⟨[], 1, [12, 15], [[12, 13, 15]]⟩,
  ⟨[(1, 3)], 1, [10, 37], [[10, 11, 37]]⟩,
  ⟨[(1, 3)], 2, [16, 38], [[37, 38, 39], [15, 16, 39]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 38]]⟩,
  ⟨[(3, 4)], 2, [17, 35], [[16, 17, 40], [33, 35, 40]]⟩,
  ⟨[(1, 4), (3, 5)], 2, [6, 7], [[6, 8, 10], [7, 8, 32]]⟩,
  ⟨[(3, 5)], 1, [34, 41], [[34, 35, 41]]⟩,
  ⟨[(5, 6)], 1, [36, 42], [[34, 36, 42]]⟩,
  ⟨[(3, 7)], 2, [3, 5], [[4, 5, 36], [3, 4, 7]]⟩,
  ⟨[(1, 7)], 1, [14, 19], [[14, 17, 19]]⟩,
  ⟨[(5, 7)], 2, [18, 21], [[18, 19, 22], [21, 22, 41]]⟩,
  ⟨[], 1, [20, 25], [[20, 21, 25]]⟩,
  ⟨[(3, 8)], 2, [24, 31], [[24, 25, 30], [30, 31, 42]]⟩,
  ⟨[], 1, [28, 29], [[28, 29, 31]]⟩,
  ⟨[], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(1, 9)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(1, 9)], 2, [23, 26], [[26, 27, 28], [23, 24, 27]]⟩,
  ⟨[(0, 1), (1, 6), (2, 4), (3, 6), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18109001, 17, 265, 2121, 70217, 2380361, 135753, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [2], [], [12], [], [], [15], [], [], [24], [], [23, 24], [], [], [], [10], [], [], [8, 10], [], [], [7], [], [1], [0, 1], [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [5, 7], [2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [12, 16], [12, 15, 16, 19, 20, 21, 22, 23, 24], [8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [2, 11], [15, 22], [15, 20, 21, 22, 23, 24], [21, 23, 24], [17], [8, 9, 10], [2, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0104


open D0104
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0104
namespace Bench.D0106
namespace D0106
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 15), (1, 18), (2, 3), (2, 15), (3, 4), (3, 13), (3, 15), (4, 5), (4, 12), (4, 13), (5, 6), (5, 11), (5, 12), (6, 7), (6, 11), (6, 17), (7, 8), (7, 17), (8, 9), (8, 14), (8, 16), (8, 17), (9, 10), (9, 14), (10, 14), (10, 18), (11, 12), (11, 16), (11, 17), (12, 13), (12, 14), (12, 16), (13, 14), (13, 15), (13, 18), (14, 16), (14, 18), (15, 18), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [14, 15, 18], [[14, 15, 18]]⟩,
  ⟨[(1, 2)], 1, [16, 30], [[15, 16, 30]]⟩,
  ⟨[], 1, [31, 35], [[30, 31, 35]]⟩,
  ⟨[(1, 4)], 2, [19, 42], [[31, 32, 42], [18, 19, 32]]⟩,
  ⟨[(2, 4)], 1, [11, 12], [[11, 12, 16]]⟩,
  ⟨[], 1, [13, 33], [[12, 13, 33]]⟩,
  ⟨[(1, 5)], 2, [36, 39], [[34, 35, 39], [33, 34, 36]]⟩,
  ⟨[(2, 5)], 2, [23, 25], [[24, 25, 42], [23, 24, 39]]⟩,
  ⟨[(3, 5)], 2, [17, 20], [[20, 21, 25], [17, 19, 21]]⟩,
  ⟨[(2, 6)], 1, [38, 40], [[36, 38, 40]]⟩,
  ⟨[(6, 7)], 1, [37, 41], [[37, 38, 41]]⟩,
  ⟨[(1, 8)], 2, [8, 10], [[9, 10, 37], [8, 9, 13]]⟩,
  ⟨[(6, 8)], 1, [28, 29], [[28, 29, 40]]⟩,
  ⟨[], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(1, 8)], 2, [0, 4], [[4, 5, 41], [0, 2, 5]]⟩,
  ⟨[(6, 8)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(1, 8), (3, 9)], 2, [22, 26], [[22, 23, 27], [26, 27, 28]]⟩,
  ⟨[(0, 6), (2, 3), (3, 7), (5, 6)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[35145, 4425, 585, 9587017, 17, 17975625, 543049, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [5], [], [3], [], [], [2, 3], [], [], [9], [], [], [19], [], [24], [], [], [13], [], [], [], [12, 13], [], [0], [0, 1], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [19, 23], [12, 13, 14, 20, 21, 24], [21, 24], [9, 18], [12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24], [12, 13, 14, 19, 20, 21, 22, 23, 24], [9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [2, 3, 8], [2, 3, 4, 5, 8, 10], [15], [2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [4, 5], [12, 13, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0106


open D0106
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0106
namespace Bench.D0110
namespace D0110
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 16), (2, 17), (3, 4), (3, 16), (4, 5), (4, 12), (4, 16), (5, 6), (5, 12), (5, 13), (6, 7), (6, 13), (7, 8), (7, 11), (7, 13), (8, 9), (8, 11), (8, 14), (9, 10), (9, 14), (9, 15), (10, 15), (10, 18), (11, 12), (11, 13), (11, 14), (12, 13), (12, 14), (12, 16), (14, 15), (14, 16), (15, 16), (15, 17), (15, 18), (16, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 42], [[4, 5, 42]]⟩,
  ⟨[(0, 2)], 2, [28, 39], [[39, 40, 42], [28, 29, 40]]⟩,
  ⟨[(2, 3)], 1, [25, 27], [[25, 27, 28]]⟩,
  ⟨[], 1, [26, 36], [[26, 27, 36]]⟩,
  ⟨[(2, 4)], 2, [37, 41], [[38, 39, 41], [36, 37, 38]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 41]]⟩,
  ⟨[(5, 6)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[(4, 7)], 2, [12, 34], [[12, 13, 35], [34, 35, 37]]⟩,
  ⟨[(0, 7), (5, 8)], 2, [3], [[3, 4, 8]]⟩,
  ⟨[(2, 7)], 1, [22, 24], [[22, 24, 26]]⟩,
  ⟨[(5, 7)], 2, [23, 30], [[23, 24, 32], [30, 32, 34]]⟩,
  ⟨[], 1, [31, 33], [[30, 31, 33]]⟩,
  ⟨[(0, 8)], 2, [11, 16], [[15, 16, 33], [11, 12, 15]]⟩,
  ⟨[(0, 8), (7, 9)], 2, [19, 21], [[20, 21, 31], [19, 20, 23]]⟩,
  ⟨[(7, 8)], 2, [14, 17], [[14, 16, 18], [17, 18, 21]]⟩,
  ⟨[(0, 1), (1, 2), (2, 6), (3, 4), (4, 6), (5, 8), (6, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1198665, 4681, 68169, 17451593, 139086409, 137, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [23], [], [], [10], [], [14], [], [], [13, 14], [], [5], [], [], [0], [], [], [0, 1], [], [3], [], [], [9], [], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 2, 4, 5, 6], [0, 1, 2], [3, 7], [4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8], [11, 13, 14], [9, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23], [10, 15], [22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0110


open D0110
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0110
noncomputable def D0078seed1_0 := weave 16 Bench.D0078.init Bench.D0079.init
noncomputable def D0078seed1_1 := weave 16 Bench.D0084.init Bench.D0085.init
noncomputable def D0078seed1_2 := weave 16 Bench.D0094.init Bench.D0104.init
noncomputable def D0078seed1_3 := weave 16 Bench.D0106.init Bench.D0110.init
noncomputable def D0078seed2_0 := weave 17 D0078seed1_0 D0078seed1_1
noncomputable def D0078seed2_1 := weave 17 D0078seed1_2 D0078seed1_3
noncomputable def D0078seed3_0 := weave 18 D0078seed2_0 D0078seed2_1
theorem D0078v0 : Verified Wide11x3.dims Wide11x3.wires D0078seed3_0 0 D0078seed3_0 := start _ _ _
theorem D0078ck9 : checkChunk Wide11x3.dims Wide11x3.wires (validMask Wide11x3.dims) 9 D0078seed3_0 = true := by decide +kernel
theorem D0078v9 : Verified Wide11x3.dims Wide11x3.wires D0078seed3_0 9 (validMask Wide11x3.dims) := chunk_verified (n:=9) Wide11x3.good Wide11x3.perm D0078v0 D0078ck9
theorem D0078split3_0 : Full Wide11x2.dims Wide11x2.wires D0078seed2_0 9 ∧ Full Wide11x2.dims Wide11x2.wires D0078seed2_1 9 :=
  split_batch (n:=18) Wide11x2.good Wide11x3.good Wide11x3.mapped rfl D0078v9
theorem D0078split2_0 : Full Wide11x1.dims Wide11x1.wires D0078seed1_0 9 ∧ Full Wide11x1.dims Wide11x1.wires D0078seed1_1 9 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0078split3_0.1
theorem D0078split2_1 : Full Wide11x1.dims Wide11x1.wires D0078seed1_2 9 ∧ Full Wide11x1.dims Wide11x1.wires D0078seed1_3 9 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0078split3_0.2
theorem D0078split1_0 : Full gs net Bench.D0078.init 9 ∧ Full gs net Bench.D0079.init 9 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0078split2_0.1
theorem D0078split1_1 : Full gs net Bench.D0084.init 9 ∧ Full gs net Bench.D0085.init 9 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0078split2_0.2
theorem D0078split1_2 : Full gs net Bench.D0094.init 9 ∧ Full gs net Bench.D0104.init 9 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0078split2_1.1
theorem D0078split1_3 : Full gs net Bench.D0106.init 9 ∧ Full gs net Bench.D0110.init 9 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0078split2_1.2
theorem Bench.D0078.result : Certified Bench.D0078.D0078.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0078.program_ok routing D0078split1_0.1
#print axioms Bench.D0078.result
theorem Bench.D0079.result : Certified Bench.D0079.D0079.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0079.program_ok routing D0078split1_0.2
#print axioms Bench.D0079.result
theorem Bench.D0084.result : Certified Bench.D0084.D0084.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0084.program_ok routing D0078split1_1.1
#print axioms Bench.D0084.result
theorem Bench.D0085.result : Certified Bench.D0085.D0085.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0085.program_ok routing D0078split1_1.2
#print axioms Bench.D0085.result
theorem Bench.D0094.result : Certified Bench.D0094.D0094.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0094.program_ok routing D0078split1_2.1
#print axioms Bench.D0094.result
theorem Bench.D0104.result : Certified Bench.D0104.D0104.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0104.program_ok routing D0078split1_2.2
#print axioms Bench.D0104.result
theorem Bench.D0106.result : Certified Bench.D0106.D0106.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0106.program_ok routing D0078split1_3.1
#print axioms Bench.D0106.result
theorem Bench.D0110.result : Certified Bench.D0110.D0110.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0110.program_ok routing D0078split1_3.2
#print axioms Bench.D0110.result
