import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0449
namespace D0449
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 14), (1, 20), (2, 3), (2, 14), (2, 17), (3, 4), (3, 15), (3, 17), (4, 5), (4, 15), (5, 6), (5, 13), (5, 15), (6, 7), (6, 13), (7, 8), (7, 13), (7, 18), (8, 9), (8, 18), (9, 10), (9, 12), (9, 18), (9, 19), (10, 11), (10, 12), (11, 12), (11, 20), (12, 19), (12, 20), (13, 15), (13, 16), (13, 18), (13, 19), (14, 16), (14, 17), (14, 19), (14, 20), (15, 16), (15, 17), (16, 17), (16, 19), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 40, 45], [[38, 40, 45]]⟩,
  ⟨[], 1, [35, 37], [[35, 37, 45]]⟩,
  ⟨[(0, 3)], 1, [39, 44], [[38, 39, 44]]⟩,
  ⟨[(2, 3)], 2, [34, 43], [[42, 43, 44], [34, 35, 42]]⟩,
  ⟨[(1, 4)], 1, [41, 47], [[40, 41, 47]]⟩,
  ⟨[(0, 5)], 1, [36, 46], [[36, 37, 46]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 46]]⟩,
  ⟨[(0, 6)], 2, [25, 33], [[32, 33, 47], [25, 27, 32]]⟩,
  ⟨[(5, 7)], 1, [20, 21], [[20, 21, 36]]⟩,
  ⟨[(0, 7)], 2, [19, 22], [[19, 21, 23], [22, 23, 26]]⟩,
  ⟨[(5, 8)], 1, [30, 31], [[30, 31, 33]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(4, 8)], 2, [0, 4], [[4, 5, 41], [0, 2, 5]]⟩,
  ⟨[(2, 8)], 2, [3, 8], [[7, 8, 39], [3, 4, 7]]⟩,
  ⟨[(4, 8), (6, 9)], 2, [24, 28], [[28, 29, 30], [24, 25, 29]]⟩,
  ⟨[(0, 9)], 1, [17, 18], [[17, 18, 20]]⟩,
  ⟨[(3, 9)], 2, [14, 16], [[14, 15, 18], [15, 16, 34]]⟩,
  ⟨[(1, 9), (6, 10)], 2, [6, 10], [[10, 11, 43], [6, 8, 11]]⟩,
  ⟨[(6, 9)], 2, [9, 12], [[9, 10, 13], [12, 13, 16]]⟩,
  ⟨[(0, 2), (1, 4), (2, 6), (3, 9), (4, 10), (5, 10), (6, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[38425161, 37449, 17, 1097, 34359775817, 265, 2249289, 139088457, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [12], [], [10], [], [], [], [3], [], [0], [], [], [0, 1], [], [4], [], [4, 6], [], [], [15], [], [], [15, 16], [], [], [8], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [19], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 5], [], [4, 6, 17], [4, 6, 15, 16, 17, 20, 21], [0, 1, 2, 3, 5, 9, 10, 23, 24, 25], [9, 10], [0, 1, 2, 3, 4, 5, 6, 9, 10, 15, 16, 17, 20, 21, 23, 24, 25, 26, 27], [11, 12], [0, 1, 5, 24], [2, 3], [0, 1, 2, 3, 5, 23, 24], [4, 6, 15, 16, 17, 20, 21, 26], [15, 16, 20], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0449


open D0449
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0449
namespace Bench.D0521
namespace D0521
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 20), (1, 21), (2, 3), (2, 18), (2, 20), (3, 4), (3, 18), (4, 5), (4, 13), (4, 16), (4, 18), (5, 6), (5, 12), (5, 16), (6, 7), (6, 12), (7, 8), (7, 12), (7, 15), (8, 9), (8, 15), (9, 10), (9, 15), (9, 17), (10, 11), (10, 17), (10, 19), (11, 19), (11, 21), (12, 14), (12, 15), (12, 16), (13, 14), (13, 16), (13, 17), (13, 18), (14, 15), (14, 16), (14, 17), (15, 17), (17, 18), (17, 19), (18, 19), (18, 20), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [28, 30, 31], [[28, 30, 31]]⟩,
  ⟨[(1, 2)], 1, [29, 45], [[29, 30, 45]]⟩,
  ⟨[], 1, [44, 46], [[44, 45, 46]]⟩,
  ⟨[], 1, [47, 48], [[46, 47, 48]]⟩,
  ⟨[(1, 4)], 2, [32, 50], [[31, 32, 49], [48, 49, 50]]⟩,
  ⟨[(1, 5)], 1, [7, 8], [[7, 8, 47]]⟩,
  ⟨[(1, 5)], 2, [3, 5], [[4, 5, 50], [3, 4, 8]]⟩,
  ⟨[(1, 6)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[], 1, [9, 14], [[9, 10, 14]]⟩,
  ⟨[(3, 7)], 2, [12, 38], [[12, 14, 39], [38, 39, 44]]⟩,
  ⟨[(4, 8)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(1, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 7)], 1, [25, 27], [[25, 27, 29]]⟩,
  ⟨[], 1, [26, 43], [[26, 27, 43]]⟩,
  ⟨[(4, 8)], 2, [36, 40], [[40, 42, 43], [36, 38, 42]]⟩,
  ⟨[(1, 9)], 2, [13, 41], [[36, 37, 41], [12, 13, 37]]⟩,
  ⟨[], 1, [33, 35], [[33, 35, 41]]⟩,
  ⟨[(8, 9)], 2, [11, 16], [[16, 17, 35], [11, 13, 17]]⟩,
  ⟨[(1, 9), (8, 10)], 2, [34], [[33, 34, 40]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 34]]⟩,
  ⟨[(8, 10)], 2, [15, 18], [[18, 19, 21], [15, 16, 19]]⟩,
  ⟨[(4, 9), (8, 10)], 2, [20, 23], [[20, 22, 24], [23, 24, 26]]⟩,
  ⟨[(0, 2), (1, 5), (2, 6), (4, 5), (6, 8), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[68169, 4681, 8590002761, 4491849, 8777, 143952457, 137, 1117030985, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [15], [], [], [22], [], [20], [], [], [], [19, 20], [], [], [7], [], [3], [], [2, 3], [], [], [0], [], [0, 1], [], [], [14], [], [29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [2, 3, 4], [6, 7], [6, 7, 8, 9, 10], [10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [17, 19, 20], [2, 3, 4, 5], [6, 7, 8], [0, 1, 2, 3, 4, 5, 11, 13], [0, 1, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20], [14, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 27, 28], [22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 22, 23, 26, 27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28], [15, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0521


open D0521
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0521
namespace Bench.D0810
namespace D0810
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 15), (2, 16), (2, 18), (2, 19), (3, 4), (3, 13), (3, 16), (4, 5), (4, 13), (5, 6), (5, 13), (5, 14), (6, 7), (6, 14), (7, 8), (7, 12), (7, 14), (8, 9), (8, 12), (9, 10), (9, 12), (9, 17), (10, 11), (10, 17), (11, 17), (11, 20), (12, 14), (12, 15), (12, 17), (12, 18), (13, 14), (13, 16), (14, 15), (14, 16), (15, 16), (15, 18), (17, 18), (17, 19), (17, 20), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [39, 40, 41], [[39, 40, 41]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 41]]⟩,
  ⟨[], 1, [6, 13], [[6, 8, 13]]⟩,
  ⟨[(1, 3)], 2, [12, 37], [[12, 13, 38], [37, 38, 40]]⟩,
  ⟨[(2, 4)], 1, [9, 42], [[7, 9, 42]]⟩,
  ⟨[(0, 4)], 2, [33, 36], [[34, 36, 42], [33, 34, 39]]⟩,
  ⟨[], 1, [35, 43], [[35, 36, 43]]⟩,
  ⟨[(0, 5)], 2, [10, 44], [[43, 44, 46], [9, 10, 46]]⟩,
  ⟨[(5, 6)], 1, [3, 4], [[3, 4, 10]]⟩,
  ⟨[(5, 6)], 2, [5, 45], [[4, 5, 47], [44, 45, 47]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 45]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(6, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 7)], 1, [17, 18], [[17, 18, 37]]⟩,
  ⟨[(3, 8)], 2, [11, 14], [[14, 15, 17], [11, 12, 15]]⟩,
  ⟨[(4, 8)], 1, [22, 23], [[22, 23, 33]]⟩,
  ⟨[(3, 8)], 2, [16, 19], [[16, 18, 20], [19, 20, 23]]⟩,
  ⟨[(0, 9)], 1, [27, 28], [[27, 28, 35]]⟩,
  ⟨[(3, 10)], 2, [21, 24], [[24, 25, 27], [21, 22, 25]]⟩,
  ⟨[(3, 9), (6, 10)], 2, [26, 29], [[29, 30, 31], [26, 28, 30]]⟩,
  ⟨[(0, 2), (1, 5), (2, 5), (3, 7), (5, 8), (6, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4802633, 4169, 280649, 137, 265, 287918153, 521, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [11], [], [], [], [], [16], [], [], [25], [], [9], [], [8, 9], [], [], [5], [], [], [5, 6], [], [3], [], [2, 3], [], [], [1], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6, 7], [5, 6, 7, 8, 9, 10, 21, 23, 24, 25, 26, 27], [2, 3, 4], [5, 6, 7, 8, 9, 10, 20, 21, 22, 23, 24, 25, 26, 27], [8, 9, 10], [23, 25], [8, 9, 10, 23, 24, 25, 26, 27], [8, 9, 10, 23, 24, 25], [26], [22], [2, 3, 4, 5, 6, 7, 8, 9, 10, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [16, 18], [11, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0810


open D0810
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0810
namespace Bench.D0817
namespace D0817
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 16), (1, 20), (2, 3), (2, 16), (3, 4), (3, 16), (3, 17), (4, 5), (4, 17), (5, 6), (5, 17), (5, 18), (6, 7), (6, 18), (7, 8), (7, 15), (7, 18), (8, 9), (8, 15), (8, 19), (9, 10), (9, 19), (10, 11), (10, 13), (10, 14), (10, 19), (11, 14), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 15), (13, 19), (14, 16), (14, 20), (15, 17), (15, 18), (15, 19), (16, 17), (16, 20), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [27, 28, 37], [[27, 28, 37]]⟩,
  ⟨[(1, 2)], 1, [26, 30], [[26, 28, 30]]⟩,
  ⟨[(1, 3)], 1, [32, 33], [[32, 33, 37]]⟩,
  ⟨[], 1, [35, 40], [[33, 35, 40]]⟩,
  ⟨[(1, 4)], 2, [31, 46], [[30, 31, 41], [40, 41, 46]]⟩,
  ⟨[(1, 5)], 1, [36, 45], [[35, 36, 45]]⟩,
  ⟨[(3, 6)], 2, [38, 42], [[32, 34, 38], [34, 36, 42]]⟩,
  ⟨[(0, 6)], 2, [29, 44], [[27, 29, 39], [38, 39, 44]]⟩,
  ⟨[(4, 6)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(1, 5)], 2, [0, 4], [[0, 2, 5], [4, 5, 46]]⟩,
  ⟨[(1, 6)], 1, [24, 25], [[24, 25, 29]]⟩,
  ⟨[(4, 6)], 2, [21, 22], [[21, 23, 25], [22, 23, 44]]⟩,
  ⟨[(0, 7)], 1, [43, 47], [[42, 43, 47]]⟩,
  ⟨[(0, 8)], 2, [18, 20], [[19, 20, 43], [18, 19, 22]]⟩,
  ⟨[(0, 8)], 1, [14, 15], [[14, 15, 47]]⟩,
  ⟨[(0, 8)], 2, [13, 16], [[13, 15, 17], [16, 17, 20]]⟩,
  ⟨[(0, 9)], 1, [11, 12], [[11, 12, 14]]⟩,
  ⟨[(3, 9)], 2, [8, 9], [[8, 10, 12], [9, 10, 45]]⟩,
  ⟨[(1, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 5), (1, 9), (2, 10), (3, 9), (4, 9), (5, 8), (6, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4448397641, 153430345, 287648073, 600393, 17, 1097, 35145, 8726857, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [14], [], [0], [], [0, 1], [], [], [2], [], [2, 4], [], [], [5], [], [], [5, 6], [], [9], [], [], [11], [], [], [], [11, 13], [26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [25, 27], [9, 11, 12, 13, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21], [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20], [27], [9, 11, 12, 13, 17, 18], [11, 13, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 24, 25, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 27], [2, 4, 5, 6, 7, 8, 10], [5, 6, 8], [9, 12], [0, 1, 3], [14, 15], [2, 4, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0817


open D0817
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0817
namespace Bench.D0818
namespace D0818
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 19), (1, 20), (2, 3), (2, 18), (2, 20), (3, 4), (3, 18), (4, 5), (4, 15), (4, 18), (5, 6), (5, 15), (6, 7), (6, 15), (6, 17), (7, 8), (7, 17), (8, 9), (8, 13), (8, 17), (9, 10), (9, 13), (9, 14), (10, 11), (10, 14), (10, 16), (11, 16), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 18), (13, 14), (13, 15), (13, 17), (14, 16), (15, 17), (15, 18), (16, 18), (16, 19), (16, 20), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [32, 33, 37], [[32, 33, 37]]⟩,
  ⟨[(1, 2)], 1, [35, 40], [[33, 35, 40]]⟩,
  ⟨[(2, 3)], 1, [36, 43], [[35, 36, 43]]⟩,
  ⟨[(0, 4)], 2, [38, 42], [[32, 34, 38], [34, 36, 42]]⟩,
  ⟨[(0, 4)], 1, [45, 46], [[43, 45, 46]]⟩,
  ⟨[(4, 5)], 1, [44, 47], [[44, 45, 47]]⟩,
  ⟨[(5, 6)], 1, [30, 31], [[30, 31, 44]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(5, 6)], 2, [0, 5], [[0, 2, 4], [4, 5, 47]]⟩,
  ⟨[(2, 6), (5, 7)], 2, [27, 28], [[28, 29, 40], [27, 29, 30]]⟩,
  ⟨[(1, 6)], 2, [24, 25], [[24, 26, 28], [25, 26, 37]]⟩,
  ⟨[(3, 7)], 1, [39, 41], [[38, 39, 41]]⟩,
  ⟨[(3, 8)], 2, [21, 23], [[21, 22, 25], [22, 23, 39]]⟩,
  ⟨[(4, 7), (5, 8)], 2, [3, 7], [[7, 8, 46], [3, 5, 8]]⟩,
  ⟨[(5, 8)], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[(3, 8)], 2, [16, 17], [[17, 18, 41], [16, 18, 20]]⟩,
  ⟨[(0, 9)], 1, [12, 13], [[12, 13, 42]]⟩,
  ⟨[(0, 10)], 2, [11, 14], [[11, 12, 15], [14, 15, 17]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [6, 9], [[6, 7, 10], [9, 10, 13]]⟩,
  ⟨[(0, 2), (1, 7), (2, 9), (3, 10), (4, 9), (6, 8), (7, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4299770441, 4803145, 69814857, 4681, 556354121, 281161, 137, 4, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [17], [], [], [], [9], [], [0], [], [], [0, 1], [], [2], [], [2, 3], [], [], [6], [], [], [6, 7], [], [10], [], [], [13], [], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27], [], [10, 14, 27], [2, 3, 5, 6, 7, 11, 12, 23], [10, 13, 14, 15, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 23, 24], [10, 14], [2, 3, 5, 6, 7, 11, 12], [6, 7, 11], [13, 15], [2, 3, 5], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22, 23, 24, 25, 26, 27], [8, 9], [17, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0818


open D0818
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0818
namespace Bench.D0820
namespace D0820
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 15), (2, 18), (3, 4), (3, 15), (4, 5), (4, 15), (4, 17), (5, 6), (5, 12), (5, 17), (6, 7), (6, 12), (6, 19), (7, 8), (7, 19), (8, 9), (8, 14), (8, 19), (9, 10), (9, 14), (10, 11), (10, 14), (10, 16), (11, 16), (11, 20), (12, 13), (12, 17), (12, 19), (13, 16), (13, 17), (13, 18), (13, 19), (14, 16), (14, 19), (15, 17), (15, 18), (16, 18), (16, 19), (16, 20), (17, 18), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [7, 8, 42], [[7, 8, 42]]⟩,
  ⟨[], 1, [41, 46], [[41, 42, 46]]⟩,
  ⟨[(1, 3)], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[], 1, [5, 47], [[4, 5, 47]]⟩,
  ⟨[], 1, [43, 45], [[43, 45, 47]]⟩,
  ⟨[(1, 6)], 2, [35, 36], [[35, 37, 43], [36, 37, 46]]⟩,
  ⟨[(2, 6)], 1, [12, 13], [[12, 13, 41]]⟩,
  ⟨[], 1, [11, 16], [[11, 13, 16]]⟩,
  ⟨[(2, 7)], 2, [15, 32], [[15, 16, 33], [32, 33, 36]]⟩,
  ⟨[(5, 7)], 2, [34, 44], [[35, 38, 44], [32, 34, 38]]⟩,
  ⟨[(0, 7), (6, 8)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(0, 7), (5, 8)], 2, [14, 19], [[18, 19, 34], [14, 15, 18]]⟩,
  ⟨[(4, 8)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(1, 8)], 2, [30], [[30, 31, 45]]⟩,
  ⟨[(4, 8)], 1, [17, 21], [[17, 19, 21]]⟩,
  ⟨[(6, 9)], 1, [39, 40], [[39, 40, 44]]⟩,
  ⟨[(6, 9)], 2, [20, 23], [[23, 24, 40], [20, 21, 24]]⟩,
  ⟨[(4, 9), (6, 10)], 2, [27, 28], [[28, 29, 39], [27, 29, 30]]⟩,
  ⟨[(6, 9)], 2, [22, 25], [[25, 26, 28], [22, 23, 26]]⟩,
  ⟨[(0, 1), (1, 3), (2, 3), (3, 5), (4, 5), (5, 7), (6, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[35401, 4295002697, 9587273, 137, 575818313, 8777, 17, 543305, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [10], [], [], [25], [], [14], [], [13, 14], [], [], [], [19], [], [12], [], [], [7], [], [], [5, 7], [], [1], [], [0, 1], [], [3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [17, 19], [11, 12], [0, 1, 2, 4, 5, 6, 7, 11, 12, 15, 16], [17, 18, 19], [13, 14, 17, 18, 19, 20, 22, 25, 26, 27], [11, 12, 16], [0, 1, 2], [4, 5, 7], [13, 14, 20], [25, 27], [0, 1, 2, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27], [0, 1, 2, 4, 5, 6, 7], [0, 1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [13, 14, 20, 25, 26, 27], [10, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0820


open D0820
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0820
namespace Bench.D0863
namespace D0863
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 16), (1, 20), (1, 21), (2, 3), (2, 16), (2, 18), (3, 4), (3, 18), (4, 5), (4, 12), (4, 18), (5, 6), (5, 12), (6, 7), (6, 12), (6, 14), (7, 8), (7, 13), (7, 14), (8, 9), (8, 13), (8, 17), (9, 10), (9, 17), (9, 19), (10, 11), (10, 19), (11, 19), (11, 21), (12, 14), (12, 15), (12, 16), (12, 18), (13, 14), (13, 15), (13, 17), (14, 15), (15, 16), (15, 17), (16, 17), (16, 18), (16, 20), (17, 19), (17, 20), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[(0, 1)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[], 1, [5, 50], [[5, 6, 50]]⟩,
  ⟨[(0, 2)], 2, [31, 48], [[31, 32, 49], [48, 49, 50]]⟩,
  ⟨[], 1, [46, 47], [[46, 47, 48]]⟩,
  ⟨[(3, 4)], 1, [27, 28], [[27, 28, 46]]⟩,
  ⟨[(3, 5)], 1, [43, 45], [[43, 45, 47]]⟩,
  ⟨[(4, 6)], 1, [23, 25], [[23, 25, 27]]⟩,
  ⟨[], 1, [24, 39], [[24, 25, 39]]⟩,
  ⟨[(5, 7)], 2, [38, 41], [[38, 39, 42], [41, 42, 43]]⟩,
  ⟨[(2, 7), (3, 8)], 2, [26, 29], [[26, 28, 30], [29, 30, 31]]⟩,
  ⟨[(0, 7), (4, 8)], 2, [4], [[4, 5, 45]]⟩,
  ⟨[(3, 7)], 1, [34, 35], [[34, 35, 41]]⟩,
  ⟨[(2, 8)], 2, [33, 37], [[33, 34, 40], [37, 38, 40]]⟩,
  ⟨[(2, 8)], 1, [36, 44], [[35, 36, 44]]⟩,
  ⟨[(3, 8)], 2, [3, 9], [[3, 4, 8], [8, 9, 44]]⟩,
  ⟨[(7, 9)], 1, [18, 19], [[18, 19, 33]]⟩,
  ⟨[(2, 9)], 2, [17, 21], [[21, 22, 37], [17, 19, 22]]⟩,
  ⟨[(5, 9)], 2, [20], [[20, 21, 24]]⟩,
  ⟨[(3, 9)], 1, [13, 14], [[13, 14, 36]]⟩,
  ⟨[(7, 9)], 2, [7, 10], [[10, 11, 14], [7, 9, 11]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [12, 15], [[12, 13, 16], [15, 16, 18]]⟩,
  ⟨[(0, 1), (1, 8), (3, 7), (4, 9), (5, 10), (6, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9353, 2266249, 562313, 17179878537, 17, 34772105, 521, 278041737, 33, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [28], [], [9], [], [], [3], [], [], [2, 3], [], [0], [], [0, 1], [], [], [], [7], [], [5], [], [], [21], [], [], [16], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [0, 1, 8], [], [2, 3, 4, 9, 10, 11], [2, 3, 4], [6, 7], [0, 1, 6, 7, 8, 12, 13], [5, 20], [0, 1, 8, 12], [2, 3, 4, 9, 10, 11, 14], [0, 1, 5, 6, 7, 8, 12, 13, 18, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20], [9, 10], [15], [21, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28], [27, 28]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0863


open D0863
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0863
namespace Bench.D0864
namespace D0864
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 18), (1, 21), (2, 3), (2, 17), (2, 21), (3, 4), (3, 17), (4, 5), (4, 13), (4, 17), (5, 6), (5, 13), (5, 20), (6, 7), (6, 19), (6, 20), (7, 8), (7, 19), (8, 9), (8, 12), (8, 14), (8, 19), (9, 10), (9, 12), (9, 16), (10, 11), (10, 16), (11, 16), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 18), (13, 14), (13, 15), (13, 17), (13, 20), (14, 19), (14, 20), (15, 17), (15, 18), (15, 21), (16, 18), (17, 21), (18, 21), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[], 1, [31, 47], [[31, 32, 47]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 47]]⟩,
  ⟨[(0, 3)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(0, 4)], 1, [35, 45], [[35, 37, 45]]⟩,
  ⟨[(0, 4)], 2, [5, 46], [[4, 5, 49], [45, 46, 49]]⟩,
  ⟨[(4, 5)], 1, [3, 8], [[3, 5, 8]]⟩,
  ⟨[(4, 5)], 2, [7, 44], [[7, 8, 48], [44, 46, 48]]⟩,
  ⟨[(0, 5)], 2, [33, 40], [[33, 35, 39], [39, 40, 44]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 40]]⟩,
  ⟨[(0, 6)], 2, [6, 9], [[9, 10, 13], [6, 7, 10]]⟩,
  ⟨[(0, 7)], 1, [11, 15], [[11, 12, 15]]⟩,
  ⟨[], 1, [16, 41], [[15, 16, 41]]⟩,
  ⟨[(5, 8)], 2, [34, 43], [[38, 41, 43], [33, 34, 38]]⟩,
  ⟨[(8, 9)], 1, [23, 24], [[23, 24, 34]]⟩,
  ⟨[(2, 10)], 2, [22, 28], [[22, 23, 27], [27, 28, 36]]⟩,
  ⟨[(1, 9)], 2, [26, 29], [[26, 28, 30], [29, 30, 31]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [25, 50], [[24, 25, 42], [42, 43, 50]]⟩,
  ⟨[(5, 9)], 2, [14, 18], [[18, 19, 50], [14, 16, 19]]⟩,
  ⟨[(5, 9)], 2, [17, 20], [[17, 18, 21], [20, 21, 25]]⟩,
  ⟨[(0, 3), (1, 4), (2, 6), (4, 7), (6, 9), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9587273, 4681, 17975881, 34369325641, 273828425, 137, 4, 281161, 68169, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [26], [], [], [], [22], [], [16], [], [], [15, 16], [], [14], [], [], [], [3], [], [0], [], [], [], [0, 1], [], [8], [], [], [6], [6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14], [10], [], [8, 9], [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 11, 13, 14], [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 18], [15, 16, 17], [13, 14], [0, 1, 4], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26], [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [20, 22], [23, 26], [2, 3]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0864


open D0864
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0864
noncomputable def D0449seed1_0 := weave 18 Bench.D0449.init Bench.D0521.init
noncomputable def D0449seed1_1 := weave 18 Bench.D0810.init Bench.D0817.init
noncomputable def D0449seed1_2 := weave 18 Bench.D0818.init Bench.D0820.init
noncomputable def D0449seed1_3 := weave 18 Bench.D0863.init Bench.D0864.init
noncomputable def D0449seed2_0 := weave 19 D0449seed1_0 D0449seed1_1
noncomputable def D0449seed2_1 := weave 19 D0449seed1_2 D0449seed1_3
noncomputable def D0449seed3_0 := weave 20 D0449seed2_0 D0449seed2_1
theorem D0449v0 : Verified Wide12x3.dims Wide12x3.wires D0449seed3_0 0 D0449seed3_0 := start _ _ _
theorem D0449ck7 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 7 D0449seed3_0 = true := by decide +kernel
theorem D0449v7 : Verified Wide12x3.dims Wide12x3.wires D0449seed3_0 7 (validMask Wide12x3.dims) := chunk_verified (n:=7) Wide12x3.good Wide12x3.perm D0449v0 D0449ck7
theorem D0449split3_0 : Full Wide12x2.dims Wide12x2.wires D0449seed2_0 7 ∧ Full Wide12x2.dims Wide12x2.wires D0449seed2_1 7 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0449v7
theorem D0449split2_0 : Full Wide12x1.dims Wide12x1.wires D0449seed1_0 7 ∧ Full Wide12x1.dims Wide12x1.wires D0449seed1_1 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0449split3_0.1
theorem D0449split2_1 : Full Wide12x1.dims Wide12x1.wires D0449seed1_2 7 ∧ Full Wide12x1.dims Wide12x1.wires D0449seed1_3 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0449split3_0.2
theorem D0449split1_0 : Full gs net Bench.D0449.init 7 ∧ Full gs net Bench.D0521.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0449split2_0.1
theorem D0449split1_1 : Full gs net Bench.D0810.init 7 ∧ Full gs net Bench.D0817.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0449split2_0.2
theorem D0449split1_2 : Full gs net Bench.D0818.init 7 ∧ Full gs net Bench.D0820.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0449split2_1.1
theorem D0449split1_3 : Full gs net Bench.D0863.init 7 ∧ Full gs net Bench.D0864.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0449split2_1.2
theorem Bench.D0449.result : Certified Bench.D0449.D0449.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0449.program_ok routing D0449split1_0.1
#print axioms Bench.D0449.result
theorem Bench.D0521.result : Certified Bench.D0521.D0521.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0521.program_ok routing D0449split1_0.2
#print axioms Bench.D0521.result
theorem Bench.D0810.result : Certified Bench.D0810.D0810.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0810.program_ok routing D0449split1_1.1
#print axioms Bench.D0810.result
theorem Bench.D0817.result : Certified Bench.D0817.D0817.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0817.program_ok routing D0449split1_1.2
#print axioms Bench.D0817.result
theorem Bench.D0818.result : Certified Bench.D0818.D0818.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0818.program_ok routing D0449split1_2.1
#print axioms Bench.D0818.result
theorem Bench.D0820.result : Certified Bench.D0820.D0820.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0820.program_ok routing D0449split1_2.2
#print axioms Bench.D0820.result
theorem Bench.D0863.result : Certified Bench.D0863.D0863.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0863.program_ok routing D0449split1_3.1
#print axioms Bench.D0863.result
theorem Bench.D0864.result : Certified Bench.D0864.D0864.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0864.program_ok routing D0449split1_3.2
#print axioms Bench.D0864.result
