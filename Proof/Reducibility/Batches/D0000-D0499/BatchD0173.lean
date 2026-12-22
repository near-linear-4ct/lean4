import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0173
namespace D0173
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 17), (3, 4), (3, 17), (3, 18), (4, 5), (4, 18), (5, 6), (5, 15), (5, 18), (6, 7), (6, 15), (7, 8), (7, 12), (7, 14), (7, 15), (8, 9), (8, 12), (9, 10), (9, 12), (9, 13), (10, 11), (10, 13), (11, 13), (11, 16), (11, 19), (12, 13), (12, 14), (13, 14), (13, 16), (14, 15), (14, 16), (14, 18), (15, 18), (16, 17), (16, 18), (16, 19), (17, 18), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 1, [30, 42], [[30, 31, 42]]⟩,
  ⟨[(0, 2)], 2, [4, 40], [[40, 42, 44], [4, 5, 44]]⟩,
  ⟨[(0, 3)], 1, [29, 35], [[29, 30, 35]]⟩,
  ⟨[], 1, [34, 37], [[34, 35, 37]]⟩,
  ⟨[(0, 4)], 2, [38, 43], [[37, 38, 41], [40, 41, 43]]⟩,
  ⟨[(0, 5)], 1, [32, 33], [[32, 33, 34]]⟩,
  ⟨[], 1, [19, 20], [[19, 20, 33]]⟩,
  ⟨[(6, 7)], 1, [18, 23], [[18, 19, 23]]⟩,
  ⟨[(5, 7)], 2, [22, 26], [[25, 26, 32], [22, 23, 25]]⟩,
  ⟨[(4, 7), (6, 8)], 2, [21, 39], [[20, 21, 36], [36, 38, 39]]⟩,
  ⟨[(0, 8)], 1, [9, 10], [[9, 10, 43]]⟩,
  ⟨[(2, 9)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(3, 8), (6, 9)], 2, [24, 27], [[27, 28, 29], [24, 26, 28]]⟩,
  ⟨[(0, 9)], 1, [14, 15], [[14, 15, 39]]⟩,
  ⟨[(7, 10)], 2, [13, 16], [[13, 14, 17], [16, 17, 21]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [8, 11], [[8, 10, 12], [11, 12, 15]]⟩,
  ⟨[(0, 1), (1, 3), (2, 6), (3, 9), (4, 10), (5, 6), (6, 7), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[600393, 71641417, 1124681, 18761, 1229269321, 17, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [24], [], [8], [], [7, 8], [], [], [0], [], [], [0, 1], [], [2], [], [], [], [2, 3], [], [14], [], [13, 14], [], [], [6], [5, 6], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [12, 13, 14], [15], [12, 13, 14, 15, 16], [5, 6, 20], [2, 3, 10], [5, 6, 12, 13, 14, 15, 16, 19, 20], [0, 1, 2, 3, 4, 10, 11], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24], [7, 8, 9], [22, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0173


open D0173
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0173
namespace Bench.D0175
namespace D0175
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 18), (3, 4), (3, 18), (3, 19), (4, 5), (4, 19), (5, 6), (5, 14), (5, 16), (5, 19), (6, 7), (6, 13), (6, 14), (7, 8), (7, 12), (7, 13), (8, 9), (8, 12), (9, 10), (9, 12), (9, 15), (9, 17), (10, 11), (10, 17), (11, 17), (11, 20), (12, 13), (12, 15), (13, 14), (13, 15), (14, 15), (14, 16), (14, 17), (15, 17), (16, 17), (16, 18), (16, 19), (16, 20), (17, 20), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [18, 19, 35], [[18, 19, 35]]⟩,
  ⟨[], 1, [36, 37], [[35, 36, 37]]⟩,
  ⟨[(0, 3)], 1, [17, 22], [[17, 18, 22]]⟩,
  ⟨[(2, 3)], 2, [21, 34], [[33, 34, 36], [21, 22, 33]]⟩,
  ⟨[(3, 4)], 1, [20, 24], [[20, 21, 24]]⟩,
  ⟨[(3, 4)], 2, [23, 27], [[23, 24, 26], [26, 27, 34]]⟩,
  ⟨[(0, 4)], 2, [28, 39], [[37, 39, 40], [27, 28, 40]]⟩,
  ⟨[], 1, [38, 41], [[38, 39, 41]]⟩,
  ⟨[], 1, [44, 45], [[41, 44, 45]]⟩,
  ⟨[(6, 7)], 1, [42, 47], [[42, 44, 47]]⟩,
  ⟨[(7, 8)], 1, [43, 46], [[42, 43, 46]]⟩,
  ⟨[(5, 9)], 2, [14, 16], [[15, 16, 43], [14, 15, 38]]⟩,
  ⟨[(1, 9)], 2, [13], [[13, 14, 19]]⟩,
  ⟨[(6, 8)], 1, [31, 32], [[31, 32, 45]]⟩,
  ⟨[(4, 9)], 2, [25, 29], [[29, 30, 31], [25, 28, 30]]⟩,
  ⟨[(4, 9)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(7, 8)], 2, [0, 4], [[4, 5, 47], [0, 2, 5]]⟩,
  ⟨[], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(5, 9)], 2, [6, 10], [[9, 10, 46], [6, 7, 9]]⟩,
  ⟨[(1, 9)], 2, [8, 11], [[8, 10, 12], [11, 12, 16]]⟩,
  ⟨[(0, 8), (1, 5), (2, 5), (3, 9), (4, 10), (5, 6), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2238793, 272713, 18761, 143796553, 35145, 278014281, 17, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [6], [], [4], [], [3, 4], [], [], [0], [], [], [], [0, 1], [], [], [11], [], [], [25], [], [22], [], [20, 22], [], [], [], [9], [8, 9], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [24, 25], [20, 21, 22], [11, 27], [20, 21, 22, 23, 24, 25], [11, 20, 21, 22, 23, 24, 25, 26, 27], [13], [11, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [19], [11, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 12, 14], [0, 1, 12], [0, 1, 2, 3, 4, 5, 6, 12, 14, 15], [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4], [5, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0175


open D0175
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0175
namespace Bench.D0202
namespace D0202
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 16), (3, 4), (3, 14), (3, 16), (4, 5), (4, 14), (5, 6), (5, 13), (5, 14), (6, 7), (6, 13), (7, 8), (7, 12), (7, 13), (8, 9), (8, 12), (9, 10), (9, 12), (9, 15), (10, 11), (10, 15), (10, 19), (11, 18), (11, 19), (12, 13), (12, 15), (13, 14), (13, 15), (13, 17), (14, 16), (14, 17), (15, 17), (15, 19), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[], 1, [30, 44], [[29, 30, 44]]⟩,
  ⟨[], 1, [42, 43], [[42, 43, 44]]⟩,
  ⟨[(2, 3)], 1, [40, 41], [[40, 41, 42]]⟩,
  ⟨[(0, 3)], 2, [0, 4], [[0, 2, 5], [4, 5, 41]]⟩,
  ⟨[(1, 4)], 1, [26, 28], [[26, 28, 30]]⟩,
  ⟨[(2, 4)], 2, [27, 38], [[38, 39, 43], [27, 28, 39]]⟩,
  ⟨[(0, 5)], 1, [36, 37], [[36, 37, 40]]⟩,
  ⟨[(0, 5)], 2, [33, 34], [[33, 35, 37], [34, 35, 38]]⟩,
  ⟨[(0, 6)], 1, [9, 10], [[9, 10, 36]]⟩,
  ⟨[(6, 7)], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(5, 7)], 2, [11, 14], [[11, 12, 15], [14, 15, 33]]⟩,
  ⟨[(1, 7), (6, 8)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(4, 8)], 1, [23, 25], [[23, 25, 27]]⟩,
  ⟨[(0, 8)], 2, [24, 31], [[24, 25, 32], [31, 32, 34]]⟩,
  ⟨[], 1, [19, 20], [[19, 20, 31]]⟩,
  ⟨[(6, 9)], 2, [13, 16], [[16, 17, 20], [13, 14, 17]]⟩,
  ⟨[(6, 9), (8, 10)], 2, [18, 21], [[21, 22, 24], [18, 19, 22]]⟩,
  ⟨[(0, 3), (1, 7), (2, 4), (3, 5), (4, 7), (5, 6), (6, 8), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[600393, 18761, 585, 35989833, 17, 34359757129, 4, 279259465],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [20], [], [9], [], [], [8, 9], [], [12], [], [], [10, 12], [], [3], [], [], [2, 3], [], [1], [], [0, 1], [], [], [7], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [19], [2, 3, 4], [0, 1, 5], [10, 11, 12], [0, 1, 2, 3, 4, 5, 6], [], [8, 9, 13], [10, 11, 12, 14], [0, 1, 2, 3, 4, 5, 6, 15], [7, 18], [8, 9, 10, 11, 12, 13, 14, 16], [20, 21], [8, 9, 10, 11, 12, 13, 14, 16, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 15, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0202


open D0202
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0202
namespace Bench.D0303
namespace D0303
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (1, 2), (1, 12), (1, 13), (2, 3), (2, 12), (2, 19), (3, 4), (3, 18), (3, 19), (3, 20), (4, 5), (4, 20), (5, 6), (5, 16), (5, 17), (5, 20), (6, 7), (6, 17), (7, 8), (7, 15), (7, 17), (8, 9), (8, 15), (9, 10), (9, 14), (9, 15), (9, 18), (10, 11), (10, 14), (11, 13), (11, 14), (12, 13), (12, 14), (12, 19), (13, 14), (14, 18), (14, 19), (15, 16), (15, 17), (15, 18), (16, 17), (16, 18), (16, 20), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[], 1, [33, 37], [[32, 33, 37]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 37]]⟩,
  ⟨[(0, 3)], 2, [0, 4], [[4, 5, 34], [0, 2, 5]]⟩,
  ⟨[(0, 3)], 1, [36, 39], [[35, 36, 39]]⟩,
  ⟨[(0, 4)], 2, [3, 8], [[3, 4, 7], [7, 8, 36]]⟩,
  ⟨[], 1, [6, 11], [[6, 8, 11]]⟩,
  ⟨[(0, 4)], 2, [10, 38], [[10, 11, 46], [38, 39, 46]]⟩,
  ⟨[], 1, [27, 29], [[27, 29, 38]]⟩,
  ⟨[], 1, [28, 42], [[28, 29, 42]]⟩,
  ⟨[], 1, [40, 44], [[40, 42, 44]]⟩,
  ⟨[(7, 8)], 1, [41, 43], [[40, 41, 43]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 43]]⟩,
  ⟨[(7, 10)], 2, [18, 47], [[44, 45, 47], [16, 18, 45]]⟩,
  ⟨[(4, 9)], 2, [12], [[10, 12, 47]]⟩,
  ⟨[(4, 8)], 2, [9, 13], [[13, 14, 18], [9, 12, 14]]⟩,
  ⟨[(1, 8), (5, 9)], 2, [26, 30], [[30, 31, 33], [26, 27, 31]]⟩,
  ⟨[(6, 9)], 1, [24, 25], [[24, 25, 28]]⟩,
  ⟨[(4, 9)], 2, [21, 23], [[21, 22, 25], [22, 23, 41]]⟩,
  ⟨[(7, 9)], 2, [15, 19], [[19, 20, 23], [15, 17, 20]]⟩,
  ⟨[(0, 2), (1, 3), (4, 5), (5, 9), (6, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 4, 153657929, 4760137, 74313, 139849, 1097, 265, 4169],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [24], [], [20], [], [], [], [19], [], [], [8], [], [], [], [7, 8], [], [1], [], [], [0, 1], [], [2], [], [], [2, 4], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15], [], [6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [5, 6], [23, 24], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [20, 21], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [0, 1, 3, 12, 13], [0, 1, 3], [0, 1, 3, 7, 8, 9, 10, 11, 12, 13, 14], [12], [7, 8, 9, 10, 11], [7, 8, 11], [17, 19], [9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0303


open D0303
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0303
namespace Bench.D0307
namespace D0307
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 15), (1, 16), (1, 20), (2, 3), (2, 13), (2, 15), (3, 4), (3, 13), (4, 5), (4, 13), (4, 18), (5, 6), (5, 17), (5, 18), (6, 7), (6, 17), (7, 8), (7, 14), (7, 17), (8, 9), (8, 12), (8, 14), (8, 16), (9, 10), (9, 12), (10, 11), (10, 12), (10, 19), (11, 19), (11, 20), (12, 16), (12, 19), (13, 14), (13, 15), (13, 18), (14, 15), (14, 16), (14, 17), (14, 18), (15, 16), (16, 19), (16, 20), (17, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 33], [[1, 2, 33]]⟩,
  ⟨[(0, 1)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[], 1, [5, 45], [[5, 6, 45]]⟩,
  ⟨[(0, 2)], 2, [32, 44], [[32, 33, 47], [44, 45, 47]]⟩,
  ⟨[(0, 3)], 1, [4, 43], [[4, 5, 43]]⟩,
  ⟨[(3, 4)], 1, [3, 9], [[3, 4, 9]]⟩,
  ⟨[], 1, [8, 37], [[8, 9, 37]]⟩,
  ⟨[(3, 5)], 2, [36, 40], [[36, 37, 39], [39, 40, 43]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 40]]⟩,
  ⟨[(5, 7)], 1, [38, 42], [[36, 38, 42]]⟩,
  ⟨[(6, 8)], 1, [20, 21], [[20, 21, 25]]⟩,
  ⟨[(6, 8)], 2, [22, 46], [[21, 22, 41], [41, 42, 46]]⟩,
  ⟨[(0, 8), (5, 9)], 2, [24, 35], [[24, 26, 34], [34, 35, 44]]⟩,
  ⟨[(2, 8)], 2, [29, 30], [[29, 31, 32], [30, 31, 35]]⟩,
  ⟨[(2, 8)], 2, [23, 27], [[23, 24, 28], [27, 28, 30]]⟩,
  ⟨[(7, 9)], 1, [13, 14], [[13, 14, 38]]⟩,
  ⟨[(3, 10)], 2, [7, 10], [[10, 11, 13], [7, 8, 11]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [12, 16], [[12, 14, 17], [16, 17, 46]]⟩,
  ⟨[(0, 9)], 2, [15, 18], [[18, 19, 22], [15, 16, 19]]⟩,
  ⟨[(0, 1), (1, 4), (2, 3), (3, 5), (5, 9), (6, 10), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18125961, 265, 2397321, 17, 33, 70793, 17545, 2291438729, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [26], [], [], [21], [], [5], [], [4, 5], [], [], [], [2], [], [1], [], [], [0, 1], [], [], [15], [0, 1, 2, 3, 4, 5, 6, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [], [7], [], [7, 8], [], [9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [7, 8, 10], [0, 1, 2, 3, 4, 5, 6, 13, 14, 16], [20, 21], [4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 13, 14, 16, 18, 20, 21], [0, 1, 2, 3, 4, 5, 6, 13, 14, 16, 18, 19, 20, 21, 22], [0, 1, 13], [0, 1, 2, 3, 13, 14], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [25, 26], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0307


open D0307
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0307
namespace Bench.D0345
namespace D0345
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 17), (3, 4), (3, 14), (3, 17), (4, 5), (4, 14), (4, 18), (5, 6), (5, 18), (6, 7), (6, 16), (6, 18), (7, 8), (7, 12), (7, 16), (8, 9), (8, 12), (9, 10), (9, 12), (9, 13), (9, 15), (10, 11), (10, 15), (11, 15), (11, 19), (12, 13), (12, 16), (13, 14), (13, 15), (13, 16), (13, 19), (14, 16), (14, 17), (14, 18), (14, 19), (15, 19), (16, 18), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [17, 18, 43], [[17, 18, 43]]⟩,
  ⟨[(1, 2)], 1, [14, 15], [[14, 15, 18]]⟩,
  ⟨[], 1, [11, 13], [[11, 13, 15]]⟩,
  ⟨[(1, 3)], 2, [12, 38], [[12, 13, 40], [38, 40, 43]]⟩,
  ⟨[], 1, [34, 36], [[34, 36, 38]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 36]]⟩,
  ⟨[(0, 5)], 2, [16, 20], [[16, 17, 21], [20, 21, 33]]⟩,
  ⟨[(3, 6)], 1, [8, 9], [[8, 9, 12]]⟩,
  ⟨[], 1, [10, 39], [[9, 10, 39]]⟩,
  ⟨[(4, 7)], 2, [37, 44], [[34, 37, 41], [39, 41, 44]]⟩,
  ⟨[(7, 8)], 1, [35, 42], [[35, 37, 42]]⟩,
  ⟨[(0, 9)], 2, [25, 27], [[26, 27, 35], [25, 26, 32]]⟩,
  ⟨[(3, 9)], 2, [19, 22], [[19, 20, 23], [22, 23, 25]]⟩,
  ⟨[(3, 9)], 1, [24, 29], [[24, 27, 29]]⟩,
  ⟨[(0, 9)], 2, [28, 31], [[28, 29, 30], [30, 31, 42]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(7, 9)], 2, [0, 4], [[0, 2, 5], [4, 5, 44]]⟩,
  ⟨[(4, 9)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(0, 4), (1, 9), (2, 10), (3, 6), (4, 9), (5, 10), (6, 10), (7, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1132873, 71911753, 585, 139020617, 149833, 17, 8521, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [2], [], [1], [], [], [0, 1], [], [16], [], [], [23], [], [], [23, 24], [], [], [17], [], [8], [], [8, 9], [], [], [], [7], [5, 7], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [8, 9, 11], [17, 18], [8, 9, 11, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [10], [8, 9, 11, 17, 18, 19], [0, 1, 2, 3, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [16, 21, 22, 23, 24, 25], [0, 1, 15], [16, 21], [0, 1, 2, 3, 14, 15], [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [23, 24, 25], [2, 3]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0345


open D0345
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0345
namespace Bench.D0366
namespace D0366
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 12), (1, 17), (1, 18), (2, 3), (2, 12), (2, 19), (3, 4), (3, 19), (4, 5), (4, 15), (4, 19), (5, 6), (5, 15), (5, 16), (6, 7), (6, 16), (7, 8), (7, 14), (7, 16), (8, 9), (8, 14), (9, 10), (9, 13), (9, 14), (10, 11), (10, 13), (10, 20), (11, 17), (11, 20), (12, 13), (12, 14), (12, 15), (12, 18), (12, 19), (13, 14), (13, 18), (13, 20), (14, 15), (14, 16), (15, 16), (15, 19), (17, 18), (17, 20), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [6, 45], [[5, 6, 45]]⟩,
  ⟨[(0, 2)], 2, [32, 47], [[31, 32, 46], [45, 46, 47]]⟩,
  ⟨[], 1, [39, 40], [[39, 40, 47]]⟩,
  ⟨[(2, 3)], 2, [28, 29], [[29, 30, 40], [28, 30, 32]]⟩,
  ⟨[(2, 4)], 1, [33, 36], [[33, 36, 39]]⟩,
  ⟨[(2, 5)], 1, [25, 26], [[25, 26, 29]]⟩,
  ⟨[(4, 5)], 2, [27, 34], [[26, 27, 38], [33, 34, 38]]⟩,
  ⟨[(0, 5), (2, 6)], 2, [4], [[4, 6, 36]]⟩,
  ⟨[], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[], 1, [9, 37], [[8, 9, 37]]⟩,
  ⟨[(2, 6)], 2, [41, 44], [[34, 35, 41], [35, 37, 44]]⟩,
  ⟨[(2, 7)], 1, [7, 11], [[7, 9, 11]]⟩,
  ⟨[(2, 7)], 2, [10, 13], [[10, 11, 14], [13, 14, 44]]⟩,
  ⟨[(6, 8)], 1, [42, 43], [[41, 42, 43]]⟩,
  ⟨[(6, 8)], 2, [12, 17], [[12, 13, 16], [16, 17, 43]]⟩,
  ⟨[], 1, [15, 19], [[15, 17, 19]]⟩,
  ⟨[(6, 9)], 2, [18, 21], [[18, 19, 22], [21, 22, 42]]⟩,
  ⟨[(0, 9)], 2, [20, 23], [[23, 24, 27], [20, 21, 24]]⟩,
  ⟨[(0, 1), (1, 5), (3, 7), (4, 8), (5, 6), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 76846217, 2397321, 9353, 136329, 4, 65, 521, 1117033609],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [26], [], [], [14], [], [], [10], [], [], [8, 10], [], [5], [], [], [4], [], [], [2, 4], [], [1], [], [], [0, 1], [], [18], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [8, 9, 10, 12, 13, 14], [15], [13, 14], [0, 1, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19], [18, 20], [2, 3, 4, 5, 6, 7], [2, 3, 4], [5, 6], [8, 9, 10], [25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0366


open D0366
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0366
namespace Bench.D0368
namespace D0368
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 12), (1, 20), (2, 3), (2, 12), (3, 4), (3, 12), (3, 14), (4, 5), (4, 14), (5, 6), (5, 13), (5, 14), (6, 7), (6, 13), (6, 17), (7, 8), (7, 17), (7, 19), (8, 9), (8, 18), (8, 19), (9, 10), (9, 18), (10, 11), (10, 15), (10, 16), (10, 18), (11, 15), (11, 20), (12, 13), (12, 14), (12, 15), (12, 20), (13, 14), (13, 15), (13, 17), (15, 16), (15, 17), (15, 20), (16, 17), (16, 18), (16, 19), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [17, 18, 39], [[17, 18, 39]]⟩,
  ⟨[(0, 2)], 1, [13, 14], [[13, 14, 17]]⟩,
  ⟨[(0, 3)], 1, [38, 41], [[38, 39, 41]]⟩,
  ⟨[(3, 4)], 1, [33, 35], [[33, 35, 38]]⟩,
  ⟨[(0, 5)], 2, [15, 34], [[33, 34, 37], [14, 15, 37]]⟩,
  ⟨[(0, 5)], 1, [36, 42], [[35, 36, 42]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 42]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(5, 6)], 2, [0, 4], [[0, 2, 5], [4, 5, 36]]⟩,
  ⟨[(5, 7)], 1, [27, 28], [[27, 28, 31]]⟩,
  ⟨[(3, 7)], 2, [29, 43], [[40, 41, 43], [28, 29, 40]]⟩,
  ⟨[], 1, [45, 46], [[43, 45, 46]]⟩,
  ⟨[(1, 8)], 2, [16, 21], [[20, 21, 46], [16, 18, 20]]⟩,
  ⟨[(1, 8), (7, 9)], 2, [30, 47], [[29, 30, 44], [44, 45, 47]]⟩,
  ⟨[(7, 8)], 2, [19, 23], [[19, 21, 24], [23, 24, 47]]⟩,
  ⟨[(7, 8)], 2, [22, 25], [[22, 23, 26], [25, 26, 30]]⟩,
  ⟨[(0, 9)], 1, [9, 10], [[9, 10, 34]]⟩,
  ⟨[(5, 10)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(4, 9), (5, 10)], 2, [8, 11], [[8, 10, 12], [11, 12, 15]]⟩,
  ⟨[(0, 6), (1, 4), (2, 5), (3, 9), (4, 10), (6, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 18761, 1097, 306784585, 575220041, 272713, 8989001, 2173257, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [17], [], [3], [], [2, 3], [], [], [0], [], [], [0, 1], [], [26], [], [], [12], [], [], [], [7], [], [5], [], [], [], [5, 6], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 22, 23], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22, 23, 24, 25, 26, 27], [17, 18], [0, 1, 23], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 25, 26, 27], [26, 27], [15], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 21, 22, 23, 24, 25, 26, 27], [5, 6, 7, 8, 9, 10, 11, 12, 13], [5, 6, 9], [5, 6, 7, 8, 9, 10], [11, 12], [7, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0368


open D0368
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0368
noncomputable def D0173seed1_0 := weave 18 Bench.D0173.init Bench.D0175.init
noncomputable def D0173seed1_1 := weave 18 Bench.D0202.init Bench.D0303.init
noncomputable def D0173seed1_2 := weave 18 Bench.D0307.init Bench.D0345.init
noncomputable def D0173seed1_3 := weave 18 Bench.D0366.init Bench.D0368.init
noncomputable def D0173seed2_0 := weave 19 D0173seed1_0 D0173seed1_1
noncomputable def D0173seed2_1 := weave 19 D0173seed1_2 D0173seed1_3
noncomputable def D0173seed3_0 := weave 20 D0173seed2_0 D0173seed2_1
theorem D0173v0 : Verified Wide12x3.dims Wide12x3.wires D0173seed3_0 0 D0173seed3_0 := start _ _ _
theorem D0173ck9 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 9 D0173seed3_0 = true := by decide +kernel
theorem D0173v9 : Verified Wide12x3.dims Wide12x3.wires D0173seed3_0 9 (validMask Wide12x3.dims) := chunk_verified (n:=9) Wide12x3.good Wide12x3.perm D0173v0 D0173ck9
theorem D0173split3_0 : Full Wide12x2.dims Wide12x2.wires D0173seed2_0 9 ∧ Full Wide12x2.dims Wide12x2.wires D0173seed2_1 9 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0173v9
theorem D0173split2_0 : Full Wide12x1.dims Wide12x1.wires D0173seed1_0 9 ∧ Full Wide12x1.dims Wide12x1.wires D0173seed1_1 9 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0173split3_0.1
theorem D0173split2_1 : Full Wide12x1.dims Wide12x1.wires D0173seed1_2 9 ∧ Full Wide12x1.dims Wide12x1.wires D0173seed1_3 9 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0173split3_0.2
theorem D0173split1_0 : Full gs net Bench.D0173.init 9 ∧ Full gs net Bench.D0175.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0173split2_0.1
theorem D0173split1_1 : Full gs net Bench.D0202.init 9 ∧ Full gs net Bench.D0303.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0173split2_0.2
theorem D0173split1_2 : Full gs net Bench.D0307.init 9 ∧ Full gs net Bench.D0345.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0173split2_1.1
theorem D0173split1_3 : Full gs net Bench.D0366.init 9 ∧ Full gs net Bench.D0368.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0173split2_1.2
theorem Bench.D0173.result : Certified Bench.D0173.D0173.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0173.program_ok routing D0173split1_0.1
#print axioms Bench.D0173.result
theorem Bench.D0175.result : Certified Bench.D0175.D0175.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0175.program_ok routing D0173split1_0.2
#print axioms Bench.D0175.result
theorem Bench.D0202.result : Certified Bench.D0202.D0202.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0202.program_ok routing D0173split1_1.1
#print axioms Bench.D0202.result
theorem Bench.D0303.result : Certified Bench.D0303.D0303.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0303.program_ok routing D0173split1_1.2
#print axioms Bench.D0303.result
theorem Bench.D0307.result : Certified Bench.D0307.D0307.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0307.program_ok routing D0173split1_2.1
#print axioms Bench.D0307.result
theorem Bench.D0345.result : Certified Bench.D0345.D0345.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0345.program_ok routing D0173split1_2.2
#print axioms Bench.D0345.result
theorem Bench.D0366.result : Certified Bench.D0366.D0366.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0366.program_ok routing D0173split1_3.1
#print axioms Bench.D0366.result
theorem Bench.D0368.result : Certified Bench.D0368.D0368.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0368.program_ok routing D0173split1_3.2
#print axioms Bench.D0368.result
