import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D3122
namespace D3122
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 16), (1, 19), (2, 3), (2, 15), (2, 16), (3, 4), (3, 14), (3, 15), (4, 5), (4, 14), (5, 6), (5, 13), (5, 14), (6, 7), (6, 13), (7, 8), (7, 12), (7, 13), (8, 9), (8, 12), (8, 17), (9, 10), (9, 17), (9, 20), (10, 11), (10, 20), (11, 18), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (14, 15), (15, 16), (16, 17), (16, 18), (16, 19), (17, 18), (17, 20), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [25, 27, 29], [[25, 27, 29]]⟩,
  ⟨[(1, 2)], 1, [26, 45], [[26, 27, 45]]⟩,
  ⟨[(1, 3)], 1, [28, 32], [[28, 29, 32]]⟩,
  ⟨[(1, 3)], 2, [30, 44], [[30, 32, 47], [44, 45, 47]]⟩,
  ⟨[(3, 4)], 1, [31, 46], [[30, 31, 46]]⟩,
  ⟨[(3, 4)], 2, [41, 43], [[42, 43, 46], [41, 42, 44]]⟩,
  ⟨[(3, 5)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(3, 4)], 2, [0, 4], [[4, 5, 43], [0, 2, 5]]⟩,
  ⟨[(2, 5)], 1, [22, 24], [[22, 24, 26]]⟩,
  ⟨[(3, 5)], 2, [23, 36], [[23, 24, 37], [36, 37, 41]]⟩,
  ⟨[(5, 6)], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[], 1, [21, 33], [[20, 21, 33]]⟩,
  ⟨[], 1, [34, 38], [[33, 34, 38]]⟩,
  ⟨[(5, 9)], 2, [39, 40], [[34, 35, 39], [35, 36, 40]]⟩,
  ⟨[(2, 8)], 2, [3, 7], [[3, 4, 8], [7, 8, 40]]⟩,
  ⟨[(2, 8)], 2, [6, 10], [[6, 7, 11], [10, 11, 39]]⟩,
  ⟨[(5, 9)], 1, [15, 16], [[15, 16, 38]]⟩,
  ⟨[(5, 9)], 2, [9, 12], [[12, 13, 16], [9, 10, 13]]⟩,
  ⟨[(5, 9), (7, 10)], 2, [14, 17], [[14, 15, 18], [17, 18, 21]]⟩,
  ⟨[(0, 4), (1, 2), (2, 8), (3, 5), (4, 7), (5, 9), (6, 10), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1200713, 37449, 1097, 137, 17, 17453641, 1380602441, 4, 139088457],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [18], [], [], [7], [], [], [5], [], [3], [], [], [2, 3], [], [0], [], [], [0, 1], [], [13], [], [], [16], [], [], [27], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27], [25, 27], [0, 1, 12], [0, 1, 2, 3, 4, 11, 12], [0, 1, 2, 3, 4, 5, 6, 9, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [13, 14], [2, 3, 4], [5, 6], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 21, 23, 24, 25, 26, 27], [17, 18], [16, 23, 24, 25, 26, 27], [16, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27], [23, 25, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3122


open D3122
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3122
namespace Bench.D3123
namespace D3123
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 13), (1, 2), (1, 12), (1, 15), (2, 3), (2, 15), (2, 20), (3, 4), (3, 20), (4, 5), (4, 19), (4, 20), (5, 6), (5, 18), (5, 19), (6, 7), (6, 17), (6, 18), (7, 8), (7, 16), (7, 17), (8, 9), (8, 16), (9, 10), (9, 14), (9, 16), (10, 11), (10, 14), (11, 13), (11, 14), (12, 13), (12, 15), (12, 17), (12, 18), (12, 19), (13, 14), (13, 17), (14, 16), (14, 17), (15, 19), (15, 20), (16, 17), (17, 18), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [0, 2, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [6, 34], [[5, 6, 34]]⟩,
  ⟨[(1, 3)], 1, [3, 33], [[2, 3, 33]]⟩,
  ⟨[], 1, [35, 39], [[33, 35, 39]]⟩,
  ⟨[(1, 5)], 1, [37, 42], [[34, 37, 42]]⟩,
  ⟨[(4, 6)], 2, [45, 46], [[36, 37, 46], [35, 36, 45]]⟩,
  ⟨[(5, 6)], 1, [19, 20], [[19, 20, 45]]⟩,
  ⟨[(5, 6)], 2, [15, 17], [[15, 16, 20], [16, 17, 46]]⟩,
  ⟨[(3, 7)], 1, [31], [[1, 3, 31]]⟩,
  ⟨[(1, 6)], 2, [32, 41], [[38, 39, 41], [31, 32, 38]]⟩,
  ⟨[], 1, [40, 44], [[40, 41, 44]]⟩,
  ⟨[(5, 7)], 2, [18, 22], [[22, 23, 44], [18, 19, 23]]⟩,
  ⟨[(4, 8)], 1, [43, 47], [[42, 43, 47]]⟩,
  ⟨[(3, 8)], 2, [12, 14], [[13, 14, 47], [12, 13, 17]]⟩,
  ⟨[(5, 9)], 1, [27, 28], [[27, 28, 40]]⟩,
  ⟨[(4, 9)], 2, [21, 24], [[21, 22, 25], [24, 25, 28]]⟩,
  ⟨[(2, 9), (3, 10)], 2, [4, 9], [[4, 6, 8], [8, 9, 43]]⟩,
  ⟨[(4, 9), (6, 10)], 2, [26, 29], [[29, 30, 32], [26, 27, 30]]⟩,
  ⟨[(5, 9), (6, 10)], 2, [7, 10], [[7, 9, 11], [10, 11, 14]]⟩,
  ⟨[(1, 4), (2, 9), (3, 10), (4, 8), (5, 8), (6, 7), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 153392273, 65, 4494481, 562321, 70801, 9361, 529],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [27], [], [], [4], [], [], [0], [], [], [0, 1], [], [], [10], [], [], [18], [], [], [13], [], [6], [], [], [6, 7], [], [3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3], [25], [26, 27], [0, 1, 4, 5, 9, 10, 11, 18, 19, 20, 21, 22, 23, 26, 27], [0, 1, 4, 5, 9, 10, 11, 19, 21, 23, 26, 27], [0, 1, 4, 5, 9, 11, 23, 26, 27], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 4, 5, 9, 10, 11, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [6, 7, 8], [6, 7, 8, 12, 13, 14], [0, 1, 4, 5, 9, 11], [4, 5], [12, 13], [18, 20], [10, 19], [0, 1, 9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3123


open D3123
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3123
namespace Bench.D3124
namespace D3124
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 15), (1, 16), (1, 19), (2, 3), (2, 15), (3, 4), (3, 15), (3, 18), (4, 5), (4, 18), (5, 6), (5, 13), (5, 14), (5, 18), (6, 7), (6, 13), (7, 8), (7, 12), (7, 13), (8, 9), (8, 12), (8, 17), (9, 10), (9, 17), (9, 20), (10, 11), (10, 20), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (14, 15), (14, 18), (15, 16), (15, 18), (16, 17), (16, 19), (17, 19), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [43, 44, 45], [[43, 44, 45]]⟩,
  ⟨[], 1, [46, 47], [[45, 46, 47]]⟩,
  ⟨[(0, 3)], 1, [36, 37], [[36, 37, 43]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 37]]⟩,
  ⟨[(2, 4)], 2, [23, 28], [[27, 28, 46], [23, 25, 27]]⟩,
  ⟨[(0, 5)], 1, [31, 32], [[31, 32, 47]]⟩,
  ⟨[(5, 6)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(1, 5)], 2, [0, 5], [[5, 6, 44], [0, 2, 6]]⟩,
  ⟨[(0, 5), (1, 6)], 2, [26, 29], [[26, 28, 30], [29, 30, 32]]⟩,
  ⟨[(1, 5), (3, 6)], 2, [4, 35], [[35, 36, 41], [4, 5, 41]]⟩,
  ⟨[(2, 6)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[], 1, [22, 33], [[21, 22, 33]]⟩,
  ⟨[(2, 7)], 2, [38, 39], [[33, 34, 38], [34, 35, 39]]⟩,
  ⟨[(7, 8)], 1, [15, 16], [[15, 16, 38]]⟩,
  ⟨[(7, 8)], 2, [17, 42], [[16, 17, 40], [39, 40, 42]]⟩,
  ⟨[], 1, [10, 11], [[10, 11, 42]]⟩,
  ⟨[(5, 10)], 2, [3, 7], [[7, 8, 10], [3, 4, 8]]⟩,
  ⟨[(5, 9), (8, 10)], 2, [9, 12], [[9, 11, 13], [12, 13, 17]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [14, 18], [[14, 15, 19], [18, 19, 22]]⟩,
  ⟨[(1, 5), (2, 8), (3, 8), (4, 7), (5, 9), (6, 10), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2380425, 37513, 70281, 17, 33, 34886281, 2185, 4, 278155913],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [19], [], [5], [], [4, 5], [], [], [2], [], [], [], [2, 3], [], [0], [], [], [0, 1], [], [13], [], [], [23], [], [], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27], [16, 17], [0, 1, 12], [0, 1, 9, 10, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15], [13, 24], [9], [2, 3, 4, 5, 6, 7, 8], [2, 3, 7], [15], [4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 24, 25], [18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 24, 25, 27], [22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3124


open D3124
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3124
namespace Bench.D3125
namespace D3125
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (0, 19), (1, 2), (1, 19), (1, 20), (2, 3), (2, 20), (3, 4), (3, 12), (3, 20), (4, 5), (4, 12), (5, 6), (5, 12), (5, 15), (6, 7), (6, 15), (6, 16), (7, 8), (7, 16), (7, 17), (8, 9), (8, 17), (8, 18), (9, 10), (9, 18), (10, 11), (10, 14), (10, 18), (11, 13), (11, 14), (12, 13), (12, 15), (12, 19), (12, 20), (13, 14), (13, 15), (13, 19), (14, 15), (14, 16), (14, 17), (14, 18), (15, 16), (16, 17), (17, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [3, 39], [[2, 3, 39]]⟩,
  ⟨[], 1, [33, 35], [[33, 35, 39]]⟩,
  ⟨[(0, 3)], 1, [32, 37], [[31, 32, 37]]⟩,
  ⟨[(2, 3)], 2, [34, 40], [[33, 34, 38], [37, 38, 40]]⟩,
  ⟨[], 1, [41, 44], [[40, 41, 44]]⟩,
  ⟨[(4, 5)], 1, [42, 45], [[41, 42, 45]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 45]]⟩,
  ⟨[(4, 7)], 2, [17, 18], [[17, 19, 21], [18, 19, 44]]⟩,
  ⟨[(3, 6)], 2, [14, 15], [[15, 16, 34], [14, 16, 18]]⟩,
  ⟨[(2, 7)], 1, [28, 29], [[28, 29, 32]]⟩,
  ⟨[(5, 7)], 2, [30, 46], [[29, 30, 43], [42, 43, 46]]⟩,
  ⟨[(4, 7)], 2, [20, 25], [[20, 22, 24], [24, 25, 46]]⟩,
  ⟨[(4, 7)], 2, [23, 26], [[26, 27, 30], [23, 25, 27]]⟩,
  ⟨[(1, 8)], 1, [0, 5], [[0, 3, 5]]⟩,
  ⟨[(0, 8)], 2, [6, 36], [[5, 6, 47], [35, 36, 47]]⟩,
  ⟨[], 1, [10, 11], [[10, 11, 36]]⟩,
  ⟨[(8, 9)], 2, [4, 7], [[7, 8, 11], [4, 6, 8]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [9, 12], [[12, 13, 15], [9, 10, 13]]⟩,
  ⟨[(1, 2), (2, 8), (3, 9), (4, 10), (5, 6), (6, 9), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1169, 4, 613569169, 70289, 545425, 4346513, 34755217, 8, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [7], [], [], [3], [], [], [2, 3], [], [1], [], [0, 1], [], [], [16], [], [], [17], [], [], [10], [], [], [9], [], [], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [14], [2, 3, 4, 5, 6, 7, 25, 26], [0, 1, 15], [2, 3, 4, 5, 6, 7], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 15, 22, 25, 26], [26], [8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21], [8, 9, 10, 11, 12, 13, 17, 19, 20], [8, 9, 10, 11, 12, 13], [8, 9, 12], [16, 18], [17, 19], [10, 11], [5, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3125


open D3125
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3125
namespace Bench.D3128
namespace D3128
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 16), (0, 20), (1, 2), (1, 20), (2, 3), (2, 19), (2, 20), (3, 4), (3, 19), (4, 5), (4, 15), (4, 17), (4, 19), (5, 6), (5, 17), (5, 18), (6, 7), (6, 18), (7, 8), (7, 13), (7, 18), (8, 9), (8, 13), (8, 14), (9, 10), (9, 14), (10, 11), (10, 12), (10, 14), (11, 12), (12, 13), (12, 14), (12, 15), (12, 16), (13, 14), (13, 15), (13, 17), (13, 18), (15, 16), (15, 17), (15, 19), (16, 19), (16, 20), (17, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [17, 18, 46], [[17, 18, 46]]⟩,
  ⟨[], 1, [39, 40], [[39, 40, 46]]⟩,
  ⟨[(2, 3)], 1, [38, 42], [[38, 39, 42]]⟩,
  ⟨[(0, 3)], 2, [12, 13], [[12, 14, 17], [13, 14, 42]]⟩,
  ⟨[(0, 4)], 1, [33, 35], [[33, 35, 38]]⟩,
  ⟨[], 1, [36, 41], [[35, 36, 41]]⟩,
  ⟨[(0, 5)], 2, [15, 44], [[41, 43, 44], [13, 15, 43]]⟩,
  ⟨[(2, 6)], 1, [22, 23], [[22, 23, 40]]⟩,
  ⟨[(6, 7)], 1, [21, 25], [[21, 22, 25]]⟩,
  ⟨[(4, 7)], 2, [26, 34], [[33, 34, 37], [25, 26, 37]]⟩,
  ⟨[(0, 8)], 1, [2, 3], [[2, 3, 36]]⟩,
  ⟨[(2, 8)], 2, [4, 47], [[3, 4, 45], [44, 45, 47]]⟩,
  ⟨[(2, 9)], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(0, 8)], 2, [29, 31], [[29, 30, 32], [30, 31, 34]]⟩,
  ⟨[(1, 8), (6, 9)], 2, [16, 19], [[16, 18, 20], [19, 20, 23]]⟩,
  ⟨[(6, 8), (7, 9)], 2, [24, 27], [[24, 26, 28], [27, 28, 31]]⟩,
  ⟨[(2, 9)], 1, [8, 9], [[8, 9, 47]]⟩,
  ⟨[(5, 10)], 2, [7, 10], [[7, 8, 11], [10, 11, 15]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [0, 5], [[5, 6, 9], [0, 4, 6]]⟩,
  ⟨[(0, 9), (1, 10), (2, 9), (3, 5), (4, 5), (5, 6), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 4789409, 69801121, 9377, 8, 17569, 267425, 289, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [1], [], [], [0, 1], [], [2], [], [], [], [2, 3], [], [23], [], [], [7], [], [], [7, 8], [], [17], [], [], [5], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 7, 8, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 12, 13, 14, 19, 20, 21], [14], [16, 17], [7, 8, 18, 23, 24, 25, 26, 27], [7, 8, 18, 23, 26, 27], [7, 8, 18], [0, 1, 2, 3, 4, 12, 13, 19, 20], [24], [2, 3, 20], [0, 1, 4, 12, 13], [12], [23, 27], [0, 1, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3128


open D3128
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3128
namespace Bench.D3129
namespace D3129
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 17), (0, 18), (1, 2), (1, 18), (2, 3), (2, 12), (2, 18), (3, 4), (3, 12), (3, 14), (4, 5), (4, 14), (4, 15), (4, 20), (5, 6), (5, 20), (6, 7), (6, 19), (6, 20), (7, 8), (7, 19), (8, 9), (8, 13), (8, 19), (9, 10), (9, 13), (9, 16), (10, 11), (10, 16), (10, 17), (11, 17), (12, 13), (12, 14), (12, 16), (12, 17), (12, 18), (13, 14), (13, 15), (13, 16), (13, 19), (14, 15), (15, 19), (15, 20), (16, 17), (17, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [14, 15, 44], [[14, 15, 44]]⟩,
  ⟨[], 1, [43, 47], [[43, 44, 47]]⟩,
  ⟨[(2, 3)], 1, [39, 41], [[39, 41, 43]]⟩,
  ⟨[(0, 4)], 2, [13, 38], [[13, 14, 42], [38, 39, 42]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 38]]⟩,
  ⟨[(3, 4)], 2, [9, 10], [[9, 11, 13], [10, 11, 34]]⟩,
  ⟨[(2, 5)], 1, [19, 20], [[19, 20, 47]]⟩,
  ⟨[(1, 5)], 2, [12, 16], [[16, 17, 20], [12, 15, 17]]⟩,
  ⟨[(0, 6)], 1, [24, 25], [[24, 25, 41]]⟩,
  ⟨[(1, 6)], 2, [18, 21], [[21, 22, 25], [18, 19, 22]]⟩,
  ⟨[(3, 7)], 1, [35, 40], [[33, 35, 40]]⟩,
  ⟨[(1, 7)], 2, [23, 28], [[27, 28, 40], [23, 24, 27]]⟩,
  ⟨[], 1, [26, 30], [[26, 28, 30]]⟩,
  ⟨[(1, 8)], 2, [31, 36], [[35, 36, 45], [30, 31, 45]]⟩,
  ⟨[], 1, [37, 46], [[36, 37, 46]]⟩,
  ⟨[], 1, [2, 3], [[2, 3, 46]]⟩,
  ⟨[(10, 11)], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(8, 10)], 2, [29], [[29, 31, 32]]⟩,
  ⟨[(2, 10)], 2, [6, 8], [[7, 8, 37], [6, 7, 10]]⟩,
  ⟨[(8, 9)], 2, [0, 4], [[0, 3, 5], [4, 5, 8]]⟩,
  ⟨[(0, 9), (1, 10), (2, 8), (3, 4), (4, 5), (5, 9), (7, 9), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 19206737, 2129, 16977, 279253585, 4, 8, 594513, 33361],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [0], [], [], [0, 1], [], [3], [], [], [20], [], [], [], [18], [], [], [17, 18], [], [15], [], [], [14, 15], [], [12], [], [], [10], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [3, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [3, 21], [3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 6, 7], [0, 1, 2], [14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27], [14, 15, 16, 17, 18, 19, 25, 26, 27], [11, 12], [14, 15, 16], [20, 23], [17, 18, 19, 26, 27], [27], [0, 1, 2, 3, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [6], [17, 18, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3129


open D3129
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3129
namespace Bench.D3130
namespace D3130
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 14), (1, 19), (2, 3), (2, 12), (2, 14), (3, 4), (3, 12), (4, 5), (4, 12), (4, 13), (5, 6), (5, 13), (6, 7), (6, 13), (6, 16), (7, 8), (7, 16), (7, 20), (8, 9), (8, 20), (9, 10), (9, 18), (9, 20), (10, 11), (10, 15), (10, 17), (10, 18), (11, 17), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (13, 16), (14, 15), (14, 17), (14, 19), (15, 16), (15, 17), (15, 18), (16, 18), (16, 20), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 40], [[4, 5, 40]]⟩,
  ⟨[(0, 2)], 2, [31, 39], [[39, 40, 46], [31, 32, 46]]⟩,
  ⟨[], 1, [38, 42], [[38, 39, 42]]⟩,
  ⟨[(2, 3)], 2, [27, 28], [[27, 29, 31], [28, 29, 42]]⟩,
  ⟨[], 1, [30, 43], [[28, 30, 43]]⟩,
  ⟨[], 1, [41, 44], [[41, 43, 44]]⟩,
  ⟨[(2, 6)], 2, [34, 36], [[35, 36, 41], [34, 35, 38]]⟩,
  ⟨[(2, 6)], 1, [45, 47], [[44, 45, 47]]⟩,
  ⟨[(4, 6)], 2, [24, 26], [[25, 26, 47], [24, 25, 30]]⟩,
  ⟨[(2, 7)], 1, [33, 37], [[33, 36, 37]]⟩,
  ⟨[(4, 8)], 1, [20, 21], [[20, 21, 45]]⟩,
  ⟨[(4, 9)], 2, [16, 17], [[17, 18, 37], [16, 18, 20]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 17]]⟩,
  ⟨[(7, 9)], 2, [11, 12], [[11, 13, 15], [12, 13, 33]]⟩,
  ⟨[(5, 10)], 1, [7, 8], [[7, 8, 34]]⟩,
  ⟨[(5, 11)], 2, [6, 9], [[6, 7, 10], [9, 10, 12]]⟩,
  ⟨[(0, 10), (5, 11)], 2, [3], [[3, 4, 8]]⟩,
  ⟨[(2, 9), (4, 10)], 2, [19, 22], [[22, 23, 26], [19, 21, 23]]⟩,
  ⟨[(0, 1), (1, 4), (2, 4), (3, 5), (5, 7), (6, 8), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 8777, 17, 290015817, 281161, 558451273, 38357577, 4, 2181705],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [26], [], [], [2], [], [3], [], [3, 4], [], [], [6], [], [6, 8], [], [], [10], [], [], [1], [], [], [0, 1], [], [], [], [14], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [3, 4, 7], [2, 5], [0, 1, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19], [3, 4, 6, 7, 8, 9, 12], [6, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22], [25, 26], [0, 1, 10, 11, 13, 14, 15, 18, 19], [21], [14, 19], [0, 1, 10, 11, 13, 15], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26], [0, 1, 13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3130


open D3130
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3130
namespace Bench.D3132
namespace D3132
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 18), (1, 2), (1, 12), (1, 13), (2, 3), (2, 13), (3, 4), (3, 13), (3, 20), (4, 5), (4, 20), (5, 6), (5, 19), (5, 20), (6, 7), (6, 19), (7, 8), (7, 14), (7, 16), (7, 17), (7, 19), (8, 9), (8, 17), (9, 10), (9, 15), (9, 17), (10, 11), (10, 15), (10, 18), (11, 18), (12, 13), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 16), (13, 20), (14, 16), (14, 19), (14, 20), (15, 17), (15, 18), (16, 17), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [26, 27, 30], [[26, 27, 30]]⟩,
  ⟨[], 1, [31, 45], [[30, 31, 45]]⟩,
  ⟨[(1, 3)], 1, [28, 44], [[27, 28, 44]]⟩,
  ⟨[(1, 3)], 2, [36, 37], [[34, 37, 45], [34, 36, 44]]⟩,
  ⟨[(1, 4)], 1, [24, 25], [[24, 25, 28]]⟩,
  ⟨[], 1, [19, 22], [[19, 22, 25]]⟩,
  ⟨[(3, 5)], 2, [21, 35], [[21, 22, 46], [35, 36, 46]]⟩,
  ⟨[(1, 6)], 1, [2, 3], [[2, 3, 37]]⟩,
  ⟨[], 1, [32], [[1, 3, 32]]⟩,
  ⟨[(2, 6)], 2, [29], [[29, 31, 32]]⟩,
  ⟨[(1, 6)], 1, [33, 39], [[33, 35, 39]]⟩,
  ⟨[(2, 7)], 2, [0, 6], [[0, 2, 5], [5, 6, 33]]⟩,
  ⟨[(2, 6), (5, 7)], 2, [20, 38], [[20, 21, 41], [38, 39, 41]]⟩,
  ⟨[(6, 7)], 1, [23, 42], [[20, 23, 42]]⟩,
  ⟨[(6, 7)], 2, [40, 47], [[42, 43, 47], [38, 40, 43]]⟩,
  ⟨[(7, 8)], 1, [10, 11], [[10, 11, 40]]⟩,
  ⟨[(5, 9)], 2, [4, 7], [[4, 6, 8], [7, 8, 10]]⟩,
  ⟨[(7, 9)], 1, [15, 16], [[15, 16, 47]]⟩,
  ⟨[(5, 9)], 2, [9, 12], [[9, 11, 13], [12, 13, 16]]⟩,
  ⟨[(5, 9), (6, 10)], 2, [14, 17], [[17, 18, 23], [14, 15, 18]]⟩,
  ⟨[(0, 2), (1, 8), (2, 7), (3, 5), (4, 6), (5, 9), (6, 10), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 65, 1200785, 151671441, 2249361, 4346513, 8, 37521, 2193],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [13], [], [], [5], [], [5, 6], [], [], [2], [], [], [2, 3], [], [1], [], [], [], [], [0, 1], [], [21], [], [], [21, 22], [], [27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [5, 6, 7], [11], [0, 1, 10], [0, 1, 2, 3, 4, 8, 10], [21, 22, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25], [19], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3132


open D3132
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3132
noncomputable def D3122seed1_0 := weave 18 Bench.D3122.init Bench.D3123.init
noncomputable def D3122seed1_1 := weave 18 Bench.D3124.init Bench.D3125.init
noncomputable def D3122seed1_2 := weave 18 Bench.D3128.init Bench.D3129.init
noncomputable def D3122seed1_3 := weave 18 Bench.D3130.init Bench.D3132.init
noncomputable def D3122seed2_0 := weave 19 D3122seed1_0 D3122seed1_1
noncomputable def D3122seed2_1 := weave 19 D3122seed1_2 D3122seed1_3
noncomputable def D3122seed3_0 := weave 20 D3122seed2_0 D3122seed2_1
theorem D3122v0 : Verified Wide12x3.dims Wide12x3.wires D3122seed3_0 0 D3122seed3_0 := start _ _ _
theorem D3122ck8 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 8 D3122seed3_0 = true := by decide +kernel
theorem D3122v8 : Verified Wide12x3.dims Wide12x3.wires D3122seed3_0 8 (validMask Wide12x3.dims) := chunk_verified (n:=8) Wide12x3.good Wide12x3.perm D3122v0 D3122ck8
theorem D3122split3_0 : Full Wide12x2.dims Wide12x2.wires D3122seed2_0 8 ∧ Full Wide12x2.dims Wide12x2.wires D3122seed2_1 8 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D3122v8
theorem D3122split2_0 : Full Wide12x1.dims Wide12x1.wires D3122seed1_0 8 ∧ Full Wide12x1.dims Wide12x1.wires D3122seed1_1 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D3122split3_0.1
theorem D3122split2_1 : Full Wide12x1.dims Wide12x1.wires D3122seed1_2 8 ∧ Full Wide12x1.dims Wide12x1.wires D3122seed1_3 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D3122split3_0.2
theorem D3122split1_0 : Full gs net Bench.D3122.init 8 ∧ Full gs net Bench.D3123.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3122split2_0.1
theorem D3122split1_1 : Full gs net Bench.D3124.init 8 ∧ Full gs net Bench.D3125.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3122split2_0.2
theorem D3122split1_2 : Full gs net Bench.D3128.init 8 ∧ Full gs net Bench.D3129.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3122split2_1.1
theorem D3122split1_3 : Full gs net Bench.D3130.init 8 ∧ Full gs net Bench.D3132.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3122split2_1.2
theorem Bench.D3122.result : Certified Bench.D3122.D3122.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3122.program_ok routing D3122split1_0.1
#print axioms Bench.D3122.result
theorem Bench.D3123.result : Certified Bench.D3123.D3123.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3123.program_ok routing D3122split1_0.2
#print axioms Bench.D3123.result
theorem Bench.D3124.result : Certified Bench.D3124.D3124.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3124.program_ok routing D3122split1_1.1
#print axioms Bench.D3124.result
theorem Bench.D3125.result : Certified Bench.D3125.D3125.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3125.program_ok routing D3122split1_1.2
#print axioms Bench.D3125.result
theorem Bench.D3128.result : Certified Bench.D3128.D3128.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3128.program_ok routing D3122split1_2.1
#print axioms Bench.D3128.result
theorem Bench.D3129.result : Certified Bench.D3129.D3129.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3129.program_ok routing D3122split1_2.2
#print axioms Bench.D3129.result
theorem Bench.D3130.result : Certified Bench.D3130.D3130.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3130.program_ok routing D3122split1_3.1
#print axioms Bench.D3130.result
theorem Bench.D3132.result : Certified Bench.D3132.D3132.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3132.program_ok routing D3122split1_3.2
#print axioms Bench.D3132.result
