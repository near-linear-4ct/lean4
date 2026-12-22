import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D3117
namespace D3117
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 14), (0, 15), (0, 16), (1, 2), (1, 14), (2, 3), (2, 12), (2, 14), (3, 4), (3, 12), (4, 5), (4, 12), (4, 17), (4, 19), (5, 6), (5, 19), (6, 7), (6, 19), (6, 20), (7, 8), (7, 18), (7, 20), (8, 9), (8, 18), (9, 10), (9, 13), (9, 18), (10, 11), (10, 13), (10, 16), (11, 16), (12, 13), (12, 14), (12, 15), (12, 17), (13, 15), (13, 16), (13, 17), (13, 18), (14, 15), (15, 16), (17, 18), (17, 19), (17, 20), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [13, 14, 36], [[13, 14, 36]]⟩,
  ⟨[(1, 2)], 1, [15, 44], [[14, 15, 44]]⟩,
  ⟨[(1, 3)], 1, [33, 39], [[33, 36, 39]]⟩,
  ⟨[], 1, [40, 43], [[39, 40, 43]]⟩,
  ⟨[(1, 4)], 2, [46, 47], [[43, 45, 46], [44, 45, 47]]⟩,
  ⟨[(3, 5)], 1, [35, 37], [[33, 35, 37]]⟩,
  ⟨[], 1, [38, 42], [[37, 38, 42]]⟩,
  ⟨[(6, 7)], 1, [30, 31], [[30, 31, 38]]⟩,
  ⟨[(1, 8)], 2, [26, 28], [[26, 27, 30], [27, 28, 40]]⟩,
  ⟨[(6, 8)], 1, [3, 4], [[3, 4, 42]]⟩,
  ⟨[], 1, [32], [[1, 4, 32]]⟩,
  ⟨[(1, 8)], 2, [29], [[29, 31, 32]]⟩,
  ⟨[(1, 7), (5, 8)], 2, [2, 34], [[34, 35, 41], [2, 3, 41]]⟩,
  ⟨[(3, 8)], 1, [19, 20], [[19, 20, 47]]⟩,
  ⟨[(4, 8)], 2, [18, 22], [[18, 20, 23], [22, 23, 46]]⟩,
  ⟨[(6, 8)], 2, [21, 24], [[24, 25, 28], [21, 22, 25]]⟩,
  ⟨[(2, 8), (4, 9)], 2, [12, 16], [[12, 15, 17], [16, 17, 19]]⟩,
  ⟨[(3, 9)], 1, [8, 9], [[8, 9, 34]]⟩,
  ⟨[(0, 10)], 2, [7, 10], [[7, 8, 11], [10, 11, 13]]⟩,
  ⟨[(0, 9), (7, 10)], 2, [0, 5], [[0, 2, 6], [5, 6, 9]]⟩,
  ⟨[(0, 9), (1, 10), (2, 9), (3, 7), (4, 8), (5, 7), (7, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[289, 153425057, 4, 8, 16, 17569, 4527265, 33953, 1119393],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [0], [], [], [0, 1], [], [2], [], [2, 3], [], [], [], [5], [], [5, 6], [], [], [], [9], [], [8], [], [], [7, 8], [], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 5, 6, 7, 8, 9, 10, 11, 18, 22, 23, 24, 25, 26, 27], [0, 1, 4], [0, 1, 4, 12, 13], [2, 3, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6, 7, 8, 9, 10, 11, 18, 22, 23, 24, 26], [7, 8, 18], [13], [16], [5, 6, 9, 10, 11, 22, 23, 26], [26], [5, 6, 11, 23, 26], [9, 10], [5, 6, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3117


open D3117
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3117
namespace Bench.D3121
namespace D3121
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 15), (1, 18), (2, 3), (2, 14), (2, 15), (3, 4), (3, 14), (4, 5), (4, 13), (4, 14), (5, 6), (5, 13), (6, 7), (6, 12), (6, 13), (7, 8), (7, 12), (7, 17), (7, 20), (8, 9), (8, 20), (9, 10), (9, 19), (9, 20), (10, 11), (10, 16), (10, 19), (11, 16), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (14, 15), (15, 16), (15, 18), (16, 17), (16, 18), (16, 19), (17, 19), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [26, 27, 47], [[26, 27, 47]]⟩,
  ⟨[], 1, [45, 46], [[45, 46, 47]]⟩,
  ⟨[(0, 3)], 1, [25, 30], [[25, 26, 30]]⟩,
  ⟨[(2, 3)], 2, [29, 42], [[29, 30, 44], [42, 44, 45]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 42]]⟩,
  ⟨[(4, 5)], 1, [35, 40], [[35, 36, 40]]⟩,
  ⟨[], 1, [41, 43], [[40, 41, 43]]⟩,
  ⟨[(3, 6)], 2, [28, 32], [[31, 32, 43], [28, 29, 31]]⟩,
  ⟨[(0, 6), (4, 7)], 2, [20, 22], [[20, 21, 37], [21, 22, 46]]⟩,
  ⟨[(6, 7)], 1, [16, 17], [[16, 17, 20]]⟩,
  ⟨[(5, 8)], 1, [34, 39], [[34, 35, 39]]⟩,
  ⟨[(5, 9)], 2, [18, 38], [[17, 18, 33], [33, 34, 38]]⟩,
  ⟨[(4, 9)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(3, 8)], 2, [0, 4], [[0, 2, 5], [4, 5, 41]]⟩,
  ⟨[(5, 8)], 2, [3, 7], [[3, 4, 8], [7, 8, 39]]⟩,
  ⟨[], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(4, 9)], 2, [9, 12], [[9, 10, 13], [12, 13, 38]]⟩,
  ⟨[(1, 9), (6, 10)], 2, [19, 23], [[23, 24, 27], [19, 22, 24]]⟩,
  ⟨[(3, 9), (6, 10)], 2, [11, 14], [[14, 15, 18], [11, 12, 15]]⟩,
  ⟨[(0, 5), (1, 8), (2, 4), (3, 8), (4, 9), (5, 10), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[150089, 4681, 137, 17, 579422793, 2181705, 4, 76106313, 4278857],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [9], [], [], [7], [], [6], [], [], [4, 6], [], [1], [], [], [0, 1], [], [15], [], [], [], [3], [], [], [2, 3], [], [], [25], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 12], [0, 1, 4, 5, 6, 12, 13], [0, 1, 4, 5, 6, 7, 8, 12, 13, 14], [2, 3, 15, 16, 17, 22, 23, 24, 25, 26, 27], [15, 16], [4, 5, 6], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27], [9, 10], [2, 3, 17, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27], [23, 25], [2, 3, 17, 26, 27], [17], [2, 3, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3121


open D3121
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3121
namespace Bench.D5074
namespace D5074
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 15), (1, 19), (2, 3), (2, 15), (2, 16), (3, 4), (3, 16), (4, 5), (4, 12), (4, 16), (4, 17), (5, 6), (5, 17), (5, 20), (6, 7), (6, 20), (7, 8), (7, 18), (7, 20), (8, 9), (8, 18), (9, 10), (9, 12), (9, 13), (9, 18), (10, 11), (10, 13), (11, 13), (11, 14), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (14, 19), (15, 16), (15, 19), (17, 18), (17, 20), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 33], [[1, 2, 33]]⟩,
  ⟨[], 1, [32, 42], [[32, 33, 42]]⟩,
  ⟨[], 1, [41, 44], [[41, 42, 44]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 44], [0, 2, 5]]⟩,
  ⟨[], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[], 1, [8, 43], [[7, 8, 43]]⟩,
  ⟨[(0, 4)], 2, [35, 37], [[35, 36, 41], [36, 37, 43]]⟩,
  ⟨[(4, 5)], 1, [34, 40], [[34, 35, 40]]⟩,
  ⟨[(5, 6)], 1, [26, 27], [[26, 27, 34]]⟩,
  ⟨[(6, 7)], 1, [28, 39], [[26, 28, 39]]⟩,
  ⟨[(4, 8)], 1, [12, 13], [[12, 13, 37]]⟩,
  ⟨[(4, 9)], 2, [14, 45], [[12, 14, 38], [38, 39, 45]]⟩,
  ⟨[(0, 8), (4, 9)], 2, [6, 9], [[6, 8, 10], [9, 10, 13]]⟩,
  ⟨[(1, 8), (5, 9)], 2, [31], [[31, 32, 40]]⟩,
  ⟨[(4, 8)], 1, [46, 47], [[45, 46, 47]]⟩,
  ⟨[(0, 9)], 2, [11, 17], [[16, 17, 46], [11, 14, 16]]⟩,
  ⟨[(4, 8), (6, 9)], 2, [25, 29], [[25, 27, 30], [29, 30, 31]]⟩,
  ⟨[(0, 9)], 1, [21, 22], [[21, 22, 47]]⟩,
  ⟨[(6, 9)], 2, [15, 18], [[18, 19, 22], [15, 17, 19]]⟩,
  ⟨[(6, 9), (7, 10)], 2, [20, 23], [[20, 21, 24], [23, 24, 28]]⟩,
  ⟨[(0, 2), (1, 3), (2, 3), (3, 5), (5, 6), (6, 7), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 143952457, 4875127369, 17, 265, 16969, 2394697, 4, 133705],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [24], [], [22], [], [], [11], [], [], [11, 12], [], [], [8], [], [], [3], [], [], [2, 3], [], [0], [], [0, 1, 2, 3, 4, 7, 8, 9, 13, 14, 16], [], [0, 1], [], [5], [5, 6], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 7, 8, 9, 13, 14, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 16, 17, 18], [11, 12, 15, 20, 21, 22], [11, 12, 15], [13], [2, 3, 4, 7, 8, 9, 13, 14], [5, 6, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [21, 22], [23, 24], [2, 3, 4, 7, 8, 9], [7, 8], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5074


open D5074
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5074
namespace Bench.D5079
namespace D5079
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 14), (0, 17), (0, 19), (1, 2), (1, 17), (2, 3), (2, 15), (2, 17), (3, 4), (3, 15), (4, 5), (4, 12), (4, 15), (4, 20), (5, 6), (5, 20), (6, 7), (6, 16), (6, 20), (7, 8), (7, 16), (8, 9), (8, 13), (8, 16), (8, 18), (9, 10), (9, 18), (10, 11), (10, 12), (10, 14), (10, 18), (11, 14), (12, 13), (12, 14), (12, 15), (12, 18), (12, 19), (12, 20), (13, 16), (13, 18), (13, 20), (14, 19), (15, 17), (15, 19), (16, 20), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 33], [[1, 2, 33]]⟩,
  ⟨[], 1, [29, 31], [[29, 31, 33]]⟩,
  ⟨[], 1, [30, 35], [[30, 31, 35]]⟩,
  ⟨[(0, 2)], 2, [4, 38], [[35, 38, 43], [2, 4, 43]]⟩,
  ⟨[(0, 3)], 1, [32, 37], [[30, 32, 37]]⟩,
  ⟨[], 1, [34, 41], [[34, 37, 41]]⟩,
  ⟨[], 1, [24, 26], [[24, 26, 41]]⟩,
  ⟨[(5, 6)], 1, [25, 40], [[24, 25, 40]]⟩,
  ⟨[(4, 6)], 2, [39, 46], [[40, 42, 46], [34, 39, 42]]⟩,
  ⟨[(0, 7)], 1, [36, 45], [[36, 38, 45]]⟩,
  ⟨[(2, 7)], 2, [3, 44], [[44, 45, 47], [3, 4, 47]]⟩,
  ⟨[(3, 7), (5, 8)], 2, [23, 27], [[27, 28, 32], [23, 26, 28]]⟩,
  ⟨[(2, 7), (6, 8)], 2, [14, 15], [[13, 15, 39], [13, 14, 36]]⟩,
  ⟨[(0, 8)], 1, [19, 20], [[19, 20, 46]]⟩,
  ⟨[(0, 8)], 2, [12, 16], [[12, 15, 17], [16, 17, 20]]⟩,
  ⟨[(5, 9)], 1, [8, 9], [[8, 9, 44]]⟩,
  ⟨[(3, 9)], 2, [0, 5], [[0, 3, 6], [5, 6, 9]]⟩,
  ⟨[(0, 9), (4, 10)], 2, [18, 21], [[21, 22, 25], [18, 19, 22]]⟩,
  ⟨[(3, 9), (7, 10)], 2, [7, 10], [[7, 8, 11], [10, 11, 14]]⟩,
  ⟨[(1, 4), (2, 9), (3, 10), (4, 8), (6, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9377, 19207329, 4, 289, 595105, 8, 69538977, 16, 33953],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [4], [], [], [4, 5], [], [0], [], [], [0, 1], [], [], [7], [], [], [7, 8], [], [3], [], [], [2, 3], [], [], [13], [], [2, 3, 7, 8, 9, 10, 12, 13, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [2, 3, 7, 8, 9, 10, 17, 18, 19], [0, 1, 4, 5, 6, 11, 14, 15, 16, 23, 24], [0, 1, 11], [2, 3, 7, 8, 9, 10, 17, 18, 19, 20, 21], [0, 1, 4, 5, 6, 11, 14, 15, 16], [10], [2, 3, 19], [20], [2, 3, 7, 8, 9, 17, 19], [24], [4, 5, 6], [4, 5, 6, 14, 15], [7, 8, 9], [15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5079


open D5079
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5079
namespace Bench.D5088
namespace D5088
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 16), (2, 17), (3, 4), (3, 16), (4, 5), (4, 15), (4, 16), (5, 6), (5, 14), (5, 15), (6, 7), (6, 14), (7, 8), (7, 13), (7, 14), (8, 9), (8, 13), (9, 10), (9, 12), (9, 13), (9, 19), (10, 11), (10, 19), (11, 18), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 30], [[1, 2, 30]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 1, [31, 44], [[30, 31, 44]]⟩,
  ⟨[], 1, [37, 38], [[37, 38, 44]]⟩,
  ⟨[(0, 4)], 2, [4, 36], [[4, 5, 43], [36, 37, 43]]⟩,
  ⟨[(0, 4)], 1, [25, 27], [[25, 27, 38]]⟩,
  ⟨[(2, 4)], 2, [24, 28], [[24, 27, 29], [28, 29, 31]]⟩,
  ⟨[(2, 5)], 1, [26, 32], [[25, 26, 32]]⟩,
  ⟨[], 1, [33, 39], [[32, 33, 39]]⟩,
  ⟨[(6, 7)], 1, [34, 40], [[33, 34, 40]]⟩,
  ⟨[(0, 8)], 2, [41, 42], [[35, 36, 42], [34, 35, 41]]⟩,
  ⟨[(3, 7)], 2, [3, 7], [[7, 8, 42], [3, 4, 8]]⟩,
  ⟨[(6, 8)], 1, [20, 21], [[20, 21, 39]]⟩,
  ⟨[(5, 9)], 2, [19, 22], [[19, 20, 23], [22, 23, 26]]⟩,
  ⟨[(6, 9)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(3, 9)], 2, [9, 12], [[9, 10, 13], [12, 13, 41]]⟩,
  ⟨[(0, 9)], 2, [11, 15], [[15, 16, 40], [11, 12, 16]]⟩,
  ⟨[(5, 9)], 2, [14, 17], [[14, 15, 18], [17, 18, 21]]⟩,
  ⟨[(0, 1), (1, 7), (2, 3), (3, 7), (4, 5), (5, 9), (6, 10), (7, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[38423113, 1198665, 35401, 4681, 137, 17, 4, 139086409],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [24], [], [], [11], [], [6], [], [], [4, 6], [], [], [3], [], [0], [], [], [0, 1], [], [7], [], [], [7, 8], [], [], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [17, 18], [7, 8, 16], [0, 1, 7, 8, 9, 15, 16], [0, 1, 2, 3, 7, 8, 9, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 24], [19], [0, 1, 9], [2, 3], [4, 5, 6], [10, 11], [20, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5088


open D5088
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5088
namespace Bench.D5091
namespace D5091
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 12), (0, 13), (0, 19), (1, 2), (1, 13), (2, 3), (2, 13), (2, 14), (3, 4), (3, 14), (3, 15), (4, 5), (4, 15), (5, 6), (5, 15), (5, 16), (6, 7), (6, 16), (6, 17), (7, 8), (7, 17), (8, 9), (8, 17), (8, 18), (9, 10), (9, 18), (10, 11), (10, 18), (10, 19), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 3, 32], [[2, 3, 32]]⟩,
  ⟨[(1, 2)], 1, [0, 6], [[0, 3, 6]]⟩,
  ⟨[], 1, [5, 8], [[5, 6, 8]]⟩,
  ⟨[(1, 3)], 2, [9, 33], [[8, 9, 39], [32, 33, 39]]⟩,
  ⟨[], 1, [34, 40], [[33, 34, 40]]⟩,
  ⟨[(3, 4)], 2, [7, 12], [[11, 12, 40], [7, 9, 11]]⟩,
  ⟨[(3, 5)], 1, [35, 41], [[34, 35, 41]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 41]]⟩,
  ⟨[(3, 7)], 2, [10, 13], [[13, 14, 16], [10, 12, 14]]⟩,
  ⟨[(5, 7)], 1, [36, 42], [[35, 36, 42]]⟩,
  ⟨[(3, 7)], 2, [15, 20], [[15, 17, 19], [19, 20, 42]]⟩,
  ⟨[(0, 8)], 1, [4, 38], [[2, 4, 38]]⟩,
  ⟨[(3, 8)], 2, [43, 44], [[37, 38, 44], [36, 37, 43]]⟩,
  ⟨[(8, 9)], 1, [24, 25], [[24, 25, 43]]⟩,
  ⟨[(0, 10)], 2, [18, 21], [[21, 22, 24], [18, 20, 22]]⟩,
  ⟨[(3, 10)], 1, [31], [[1, 4, 31]]⟩,
  ⟨[(8, 9)], 2, [28, 29], [[29, 30, 44], [28, 30, 31]]⟩,
  ⟨[(0, 9)], 2, [23, 26], [[23, 25, 27], [26, 27, 29]]⟩,
  ⟨[(0, 2), (2, 4), (3, 6), (4, 5), (5, 7), (6, 8), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 545, 4257, 140449, 1090721, 35955873, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [], [24], [], [23, 24], [], [], [19], [], [], [15], [], [14, 15], [], [], [11], [], [], [6], [], [5, 6], [], [], [0], [], [0, 1], [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [25], [21, 22, 23, 24, 25], [18, 19, 20, 21, 22, 23, 24, 25], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [10], [21, 23, 24], [18, 19], [14, 15, 16], [11, 12], [5, 6, 7], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5091


open D5091
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5091
namespace Bench.D5092
namespace D5092
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 12), (1, 18), (2, 3), (2, 12), (2, 13), (3, 4), (3, 13), (4, 5), (4, 13), (4, 14), (5, 6), (5, 14), (5, 15), (6, 7), (6, 15), (7, 8), (7, 15), (7, 16), (8, 9), (8, 16), (9, 10), (9, 16), (9, 17), (9, 19), (10, 11), (10, 19), (11, 18), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [30, 31, 44], [[30, 31, 44]]⟩,
  ⟨[], 1, [42, 43], [[42, 43, 44]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 43]]⟩,
  ⟨[(1, 3)], 2, [24, 28], [[24, 27, 29], [28, 29, 31]]⟩,
  ⟨[(0, 4)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(2, 4)], 2, [4, 36], [[36, 37, 42], [4, 5, 37]]⟩,
  ⟨[(1, 4)], 2, [25, 35], [[25, 26, 41], [35, 36, 41]]⟩,
  ⟨[(1, 5)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[], 1, [8, 32], [[7, 8, 32]]⟩,
  ⟨[(1, 7)], 1, [34, 40], [[34, 35, 40]]⟩,
  ⟨[(1, 8)], 2, [38, 39], [[32, 33, 38], [33, 34, 39]]⟩,
  ⟨[(1, 8)], 1, [20, 21], [[20, 21, 40]]⟩,
  ⟨[(4, 8)], 2, [19, 22], [[22, 23, 25], [19, 21, 23]]⟩,
  ⟨[(1, 9)], 1, [15, 16], [[15, 16, 39]]⟩,
  ⟨[(4, 9)], 2, [14, 17], [[14, 16, 18], [17, 18, 20]]⟩,
  ⟨[(4, 9), (7, 10)], 2, [11, 12], [[12, 13, 38], [11, 13, 15]]⟩,
  ⟨[(6, 9)], 2, [6, 9], [[6, 8, 10], [9, 10, 12]]⟩,
  ⟨[(0, 2), (1, 5), (2, 9), (3, 10), (4, 6), (5, 6), (6, 7), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 265, 8777, 68169, 2247241, 71977545, 4, 139086409],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [19], [], [14], [], [], [0], [], [0, 1], [], [], [3], [], [], [4], [], [4, 5], [], [], [8], [], [7, 8], [], [], [], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25], [21, 22], [13, 14], [0, 1, 2, 10, 13, 14], [0, 1, 2, 3, 6, 10, 11, 13, 14], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [18, 19], [0, 1, 2], [3, 6], [4, 5, 9], [7, 8, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5092


open D5092
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5092
namespace Bench.D5097
namespace D5097
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 17), (3, 4), (3, 12), (3, 17), (4, 5), (4, 12), (5, 6), (5, 12), (5, 13), (5, 20), (6, 7), (6, 20), (7, 8), (7, 18), (7, 20), (8, 9), (8, 14), (8, 18), (9, 10), (9, 14), (9, 15), (10, 11), (10, 15), (10, 16), (11, 16), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 18), (13, 20), (14, 15), (14, 18), (15, 16), (16, 17), (16, 19), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 39, 42], [[38, 39, 42]]⟩,
  ⟨[(1, 2)], 1, [40, 47], [[39, 40, 47]]⟩,
  ⟨[(2, 3)], 1, [15, 16], [[15, 16, 40]]⟩,
  ⟨[(0, 4)], 2, [14, 34], [[14, 15, 33], [33, 34, 38]]⟩,
  ⟨[(1, 4)], 1, [23, 24], [[23, 24, 42]]⟩,
  ⟨[(4, 5)], 1, [22, 26], [[22, 23, 26]]⟩,
  ⟨[(1, 5)], 2, [27, 35], [[26, 27, 41], [34, 35, 41]]⟩,
  ⟨[(2, 5), (4, 6)], 2, [19, 21], [[20, 21, 47], [19, 20, 24]]⟩,
  ⟨[(2, 6)], 1, [25, 29], [[25, 27, 29]]⟩,
  ⟨[(4, 6)], 2, [30, 36], [[29, 30, 43], [35, 36, 43]]⟩,
  ⟨[], 1, [37, 44], [[36, 37, 44]]⟩,
  ⟨[], 1, [45, 46], [[44, 45, 46]]⟩,
  ⟨[(6, 9)], 2, [28, 32], [[31, 32, 45], [28, 30, 31]]⟩,
  ⟨[(0, 8), (2, 9)], 2, [13, 17], [[17, 18, 21], [13, 16, 18]]⟩,
  ⟨[(2, 9)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(6, 8)], 2, [0, 4], [[4, 5, 46], [0, 2, 5]]⟩,
  ⟨[(7, 9)], 1, [9, 10], [[9, 10, 37]]⟩,
  ⟨[(7, 9)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(3, 9), (7, 10)], 2, [8, 11], [[8, 9, 12], [11, 12, 14]]⟩,
  ⟨[(0, 8), (1, 3), (2, 7), (3, 9), (4, 10), (5, 6), (6, 7), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 35145, 9054537, 139077961, 1112156489, 17, 1190217, 4, 67913],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [6], [], [3], [], [], [2, 3], [], [0], [], [0, 1], [], [], [], [9], [], [], [8, 9], [], [], [18], [], [21], [], [], [16], [], [11], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 23], [0, 1, 8, 9, 17, 18, 22, 23, 24, 25, 26, 27], [0, 1, 8, 9, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 8, 9, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4], [8, 9, 17, 18, 22, 25, 26, 27], [8, 9, 17, 25, 26], [25], [19, 21], [18, 22], [14, 16], [0, 1, 2, 3, 4, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6], [8, 9, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5097


open D5097
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5097
noncomputable def D3117seed1_0 := weave 18 Bench.D3117.init Bench.D3121.init
noncomputable def D3117seed1_1 := weave 18 Bench.D5074.init Bench.D5079.init
noncomputable def D3117seed1_2 := weave 18 Bench.D5088.init Bench.D5091.init
noncomputable def D3117seed1_3 := weave 18 Bench.D5092.init Bench.D5097.init
noncomputable def D3117seed2_0 := weave 19 D3117seed1_0 D3117seed1_1
noncomputable def D3117seed2_1 := weave 19 D3117seed1_2 D3117seed1_3
noncomputable def D3117seed3_0 := weave 20 D3117seed2_0 D3117seed2_1
theorem D3117v0 : Verified Wide12x3.dims Wide12x3.wires D3117seed3_0 0 D3117seed3_0 := start _ _ _
theorem D3117ck10 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 10 D3117seed3_0 = true := by decide +kernel
theorem D3117v10 : Verified Wide12x3.dims Wide12x3.wires D3117seed3_0 10 (validMask Wide12x3.dims) := chunk_verified (n:=10) Wide12x3.good Wide12x3.perm D3117v0 D3117ck10
theorem D3117split3_0 : Full Wide12x2.dims Wide12x2.wires D3117seed2_0 10 ∧ Full Wide12x2.dims Wide12x2.wires D3117seed2_1 10 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D3117v10
theorem D3117split2_0 : Full Wide12x1.dims Wide12x1.wires D3117seed1_0 10 ∧ Full Wide12x1.dims Wide12x1.wires D3117seed1_1 10 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D3117split3_0.1
theorem D3117split2_1 : Full Wide12x1.dims Wide12x1.wires D3117seed1_2 10 ∧ Full Wide12x1.dims Wide12x1.wires D3117seed1_3 10 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D3117split3_0.2
theorem D3117split1_0 : Full gs net Bench.D3117.init 10 ∧ Full gs net Bench.D3121.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3117split2_0.1
theorem D3117split1_1 : Full gs net Bench.D5074.init 10 ∧ Full gs net Bench.D5079.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3117split2_0.2
theorem D3117split1_2 : Full gs net Bench.D5088.init 10 ∧ Full gs net Bench.D5091.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3117split2_1.1
theorem D3117split1_3 : Full gs net Bench.D5092.init 10 ∧ Full gs net Bench.D5097.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3117split2_1.2
theorem Bench.D3117.result : Certified Bench.D3117.D3117.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3117.program_ok routing D3117split1_0.1
#print axioms Bench.D3117.result
theorem Bench.D3121.result : Certified Bench.D3121.D3121.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3121.program_ok routing D3117split1_0.2
#print axioms Bench.D3121.result
theorem Bench.D5074.result : Certified Bench.D5074.D5074.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5074.program_ok routing D3117split1_1.1
#print axioms Bench.D5074.result
theorem Bench.D5079.result : Certified Bench.D5079.D5079.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5079.program_ok routing D3117split1_1.2
#print axioms Bench.D5079.result
theorem Bench.D5088.result : Certified Bench.D5088.D5088.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5088.program_ok routing D3117split1_2.1
#print axioms Bench.D5088.result
theorem Bench.D5091.result : Certified Bench.D5091.D5091.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5091.program_ok routing D3117split1_2.2
#print axioms Bench.D5091.result
theorem Bench.D5092.result : Certified Bench.D5092.D5092.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5092.program_ok routing D3117split1_3.1
#print axioms Bench.D5092.result
theorem Bench.D5097.result : Certified Bench.D5097.D5097.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5097.program_ok routing D3117split1_3.2
#print axioms Bench.D5097.result
