import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D2929
namespace D2929
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 17), (0, 19), (1, 2), (1, 19), (2, 3), (2, 19), (2, 20), (3, 4), (3, 20), (4, 5), (4, 18), (4, 20), (5, 6), (5, 18), (6, 7), (6, 12), (6, 18), (7, 8), (7, 12), (7, 13), (8, 9), (8, 13), (8, 15), (9, 10), (9, 15), (10, 11), (10, 15), (10, 16), (11, 16), (11, 17), (12, 13), (12, 14), (12, 16), (12, 17), (12, 18), (13, 15), (13, 16), (14, 17), (14, 18), (14, 19), (14, 20), (15, 16), (16, 17), (17, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [32, 34, 38], [[32, 34, 38]]⟩,
  ⟨[(0, 2)], 1, [20, 21], [[20, 21, 32]]⟩,
  ⟨[(0, 3)], 1, [37, 43], [[37, 38, 43]]⟩,
  ⟨[(0, 4)], 2, [19, 24], [[23, 24, 37], [19, 21, 23]]⟩,
  ⟨[(1, 4)], 1, [35, 44], [[34, 35, 44]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 44]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[], 1, [3, 45], [[2, 3, 45]]⟩,
  ⟨[(4, 6)], 2, [33, 41], [[39, 41, 45], [33, 35, 39]]⟩,
  ⟨[(0, 6), (5, 7)], 2, [27, 28], [[27, 29, 30], [28, 29, 43]]⟩,
  ⟨[(2, 7)], 1, [16, 17], [[16, 17, 20]]⟩,
  ⟨[(0, 7)], 2, [18, 40], [[17, 18, 36], [33, 36, 40]]⟩,
  ⟨[(5, 7)], 2, [46, 47], [[40, 42, 46], [41, 42, 47]]⟩,
  ⟨[(1, 7), (2, 8)], 2, [22, 25], [[22, 24, 26], [25, 26, 28]]⟩,
  ⟨[(2, 8)], 1, [7, 8], [[7, 8, 47]]⟩,
  ⟨[(4, 9)], 2, [0, 4], [[0, 3, 5], [4, 5, 7]]⟩,
  ⟨[(5, 9)], 1, [14, 15], [[14, 15, 18]]⟩,
  ⟨[(1, 9)], 2, [11, 13], [[11, 12, 15], [12, 13, 46]]⟩,
  ⟨[(4, 9)], 2, [6, 9], [[6, 8, 10], [9, 10, 13]]⟩,
  ⟨[(0, 8), (1, 5), (2, 9), (3, 10), (6, 8), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[150097, 2181713, 8590084689, 17386065, 575228497, 4, 4689, 8, 273],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [5], [], [5, 6], [], [], [0], [], [], [0, 1], [], [2], [], [], [2, 4], [], [14], [], [], [24], [], [], [8], [], [8, 9], [], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27], [14, 26], [], [8, 9, 14, 16, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 17, 18, 19], [2, 4, 12], [23, 24], [8, 9, 16, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 17, 19], [2, 4, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13], [0, 1, 2, 3, 4, 10, 12, 13], [8, 9, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27], [19], [0, 1, 3], [5, 6, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2929


open D2929
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2929
namespace Bench.D3097
namespace D3097
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (0, 19), (1, 2), (1, 13), (1, 16), (2, 3), (2, 16), (3, 4), (3, 15), (3, 16), (4, 5), (4, 15), (5, 6), (5, 12), (5, 14), (5, 15), (6, 7), (6, 14), (7, 8), (7, 14), (7, 17), (8, 9), (8, 17), (8, 18), (9, 10), (9, 18), (10, 11), (10, 18), (10, 20), (11, 12), (11, 19), (11, 20), (12, 14), (12, 15), (12, 17), (12, 19), (12, 20), (13, 15), (13, 16), (13, 19), (14, 17), (15, 16), (15, 19), (17, 18), (17, 20), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 32], [[1, 3, 32]]⟩,
  ⟨[], 1, [31, 37], [[31, 32, 37]]⟩,
  ⟨[], 1, [35, 44], [[35, 37, 44]]⟩,
  ⟨[(0, 2)], 2, [2, 39], [[39, 41, 44], [2, 3, 41]]⟩,
  ⟨[(2, 3)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(2, 3)], 2, [6, 43], [[5, 6, 40], [39, 40, 43]]⟩,
  ⟨[(3, 4)], 1, [4, 8], [[4, 6, 8]]⟩,
  ⟨[(3, 4)], 2, [7, 10], [[10, 11, 43], [7, 8, 11]]⟩,
  ⟨[(0, 5)], 1, [15, 17], [[15, 17, 35]]⟩,
  ⟨[(0, 5)], 2, [9, 12], [[12, 13, 17], [9, 10, 13]]⟩,
  ⟨[(1, 6)], 1, [33, 38], [[31, 33, 38]]⟩,
  ⟨[], 1, [36, 46], [[36, 38, 46]]⟩,
  ⟨[(0, 8)], 2, [16, 42], [[34, 36, 42], [15, 16, 34]]⟩,
  ⟨[(6, 8)], 1, [28, 30], [[28, 30, 33]]⟩,
  ⟨[(0, 8)], 2, [29, 45], [[45, 46, 47], [29, 30, 47]]⟩,
  ⟨[(7, 9)], 1, [14, 19], [[14, 16, 19]]⟩,
  ⟨[(6, 9)], 2, [18, 22], [[18, 19, 21], [21, 22, 42]]⟩,
  ⟨[(7, 9)], 2, [20, 25], [[20, 22, 24], [24, 25, 45]]⟩,
  ⟨[(8, 9)], 2, [23, 26], [[23, 25, 27], [26, 27, 29]]⟩,
  ⟨[(0, 2), (1, 3), (2, 4), (3, 5), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37521, 4, 70289, 1169, 65, 4477585, 34886289, 8, 1150571153],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [22], [], [], [19], [], [], [18, 19], [], [15], [], [], [], [14, 15], [], [6], [], [4, 6], [], [], [2], [], [], [0], [], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [9], [11], [14, 15, 16], [4, 5, 6, 10, 11], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12], [17, 18, 19, 20, 21, 22], [20, 22], [24], [4, 5, 6], [17, 18, 19], [17, 18, 19, 20, 21, 22, 23, 24], [2, 3], [0, 1, 2, 3, 7, 8], [0, 1, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3097


open D3097
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3097
namespace Bench.D3105
namespace D3105
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 13), (0, 16), (1, 2), (1, 16), (2, 3), (2, 14), (2, 15), (2, 16), (3, 4), (3, 15), (4, 5), (4, 12), (4, 15), (4, 17), (4, 21), (5, 6), (5, 21), (6, 7), (6, 20), (6, 21), (7, 8), (7, 19), (7, 20), (8, 9), (8, 19), (9, 10), (9, 18), (9, 19), (10, 11), (10, 18), (11, 12), (11, 13), (11, 18), (12, 13), (12, 14), (12, 15), (12, 17), (12, 18), (13, 14), (13, 16), (14, 15), (14, 16), (17, 18), (17, 20), (17, 21), (18, 19), (18, 20), (19, 20), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 33], [[1, 2, 33]]⟩,
  ⟨[(0, 1)], 1, [3, 41], [[2, 3, 41]]⟩,
  ⟨[], 1, [40, 43], [[40, 41, 43]]⟩,
  ⟨[(0, 3)], 2, [32, 36], [[32, 33, 35], [35, 36, 40]]⟩,
  ⟨[(0, 3)], 1, [7, 9], [[7, 9, 43]]⟩,
  ⟨[(0, 4)], 2, [8, 37], [[7, 8, 42], [36, 37, 42]]⟩,
  ⟨[], 1, [13, 14], [[13, 14, 37]]⟩,
  ⟨[(3, 4)], 2, [6, 10], [[6, 8, 11], [10, 11, 14]]⟩,
  ⟨[(3, 5)], 1, [15, 38], [[13, 15, 38]]⟩,
  ⟨[(2, 5)], 2, [34, 44], [[38, 39, 44], [32, 34, 39]]⟩,
  ⟨[], 1, [45, 48], [[44, 45, 48]]⟩,
  ⟨[(2, 7)], 2, [16, 50], [[45, 46, 50], [15, 16, 46]]⟩,
  ⟨[(0, 6), (1, 7)], 2, [0, 4], [[0, 3, 5], [4, 5, 9]]⟩,
  ⟨[(0, 7)], 1, [12, 18], [[12, 16, 18]]⟩,
  ⟨[(1, 7)], 2, [17, 20], [[17, 18, 21], [20, 21, 50]]⟩,
  ⟨[(2, 8)], 1, [47, 49], [[47, 48, 49]]⟩,
  ⟨[(2, 8)], 2, [19, 23], [[23, 24, 49], [19, 20, 24]]⟩,
  ⟨[(5, 9)], 1, [30, 31], [[30, 31, 34]]⟩,
  ⟨[(2, 9)], 2, [27, 29], [[27, 28, 31], [28, 29, 47]]⟩,
  ⟨[(5, 9)], 2, [22, 25], [[22, 23, 26], [25, 26, 29]]⟩,
  ⟨[(0, 6), (1, 6), (2, 4), (4, 6), (5, 7), (6, 8), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9297, 4, 145, 273, 8, 33873, 306844753, 9049169, 1184849, 66641],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [11], [], [], [], [11, 12], [], [19], [], [], [19, 20], [], [], [], [10], [], [], [8, 10], [], [], [6], [], [0], [], [], [0, 1], [], [2], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [2, 4], [11, 12, 19, 20, 21, 22, 23, 24, 26, 27, 28], [19, 20, 21, 22, 23], [19, 20, 21], [18], [0, 1, 3, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 18], [11, 12, 24, 27, 28], [28], [22], [11, 12, 24], [0, 1, 3, 5, 6, 7, 8, 9, 10, 13, 14, 15], [8, 9, 10, 13, 14], [14], [0, 1, 3], [0, 1, 3, 5, 6, 7], [5, 6], [8, 9, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3105


open D3105
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3105
namespace Bench.D3106
namespace D3106
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (0, 14), (0, 18), (1, 2), (1, 14), (2, 3), (2, 14), (2, 15), (3, 4), (3, 15), (3, 19), (4, 5), (4, 19), (5, 6), (5, 12), (5, 16), (5, 17), (5, 19), (6, 7), (6, 16), (6, 21), (7, 8), (7, 20), (7, 21), (8, 9), (8, 20), (9, 10), (9, 13), (9, 20), (10, 11), (10, 13), (10, 18), (11, 18), (12, 13), (12, 14), (12, 16), (12, 17), (12, 18), (13, 16), (13, 18), (13, 20), (13, 21), (14, 15), (14, 17), (15, 17), (15, 19), (16, 21), (17, 19), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 34], [[1, 4, 34]]⟩,
  ⟨[], 1, [31, 33], [[31, 33, 34]]⟩,
  ⟨[(0, 2)], 1, [2, 39], [[2, 4, 39]]⟩,
  ⟨[(0, 2)], 2, [32, 35], [[32, 33, 41], [35, 39, 41]]⟩,
  ⟨[], 1, [37, 40], [[35, 37, 40]]⟩,
  ⟨[], 1, [43, 48], [[40, 43, 48]]⟩,
  ⟨[(3, 5)], 1, [16, 17], [[16, 17, 37]]⟩,
  ⟨[(3, 5)], 2, [15, 22], [[21, 22, 48], [15, 17, 21]]⟩,
  ⟨[], 1, [20, 25], [[20, 22, 25]]⟩,
  ⟨[(4, 6)], 2, [24, 42], [[42, 43, 50], [24, 25, 50]]⟩,
  ⟨[(0, 7)], 1, [3, 36], [[2, 3, 36]]⟩,
  ⟨[(3, 7)], 2, [18, 45], [[36, 38, 45], [16, 18, 38]]⟩,
  ⟨[(0, 7), (2, 8)], 2, [28, 30], [[28, 29, 32], [29, 30, 42]]⟩,
  ⟨[(6, 7)], 2, [23, 26], [[26, 27, 30], [23, 24, 27]]⟩,
  ⟨[(0, 8)], 1, [19, 49], [[18, 19, 49]]⟩,
  ⟨[(2, 8)], 2, [44, 47], [[44, 45, 46], [46, 47, 49]]⟩,
  ⟨[(8, 9)], 1, [8, 9], [[8, 9, 44]]⟩,
  ⟨[(8, 9)], 2, [7, 12], [[11, 12, 47], [7, 9, 11]]⟩,
  ⟨[(2, 9)], 2, [10, 13], [[10, 12, 14], [13, 14, 19]]⟩,
  ⟨[(3, 9), (8, 10)], 2, [0, 5], [[0, 3, 6], [5, 6, 8]]⟩,
  ⟨[(0, 9), (1, 10), (4, 8), (6, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 613459105, 8, 545, 140449, 271521, 16, 4257, 17867937, 4236449],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [0], [], [0, 1], [], [], [5], [], [], [2], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 16], [], [], [2, 3], [], [21], [], [], [], [19], [], [11], [], [], [10, 11], [], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 16, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 16], [27], [10, 11, 13, 17, 18, 19, 20, 21, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27], [10, 11, 13], [10, 11, 13, 17, 18, 19], [0, 1, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [2, 3, 4, 5, 8, 9], [4, 5], [20, 21], [2, 3, 9], [18, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3106


open D3106
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3106
namespace Bench.D3107
namespace D3107
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (0, 14), (0, 18), (1, 2), (1, 14), (2, 3), (2, 14), (2, 15), (3, 4), (3, 15), (3, 19), (4, 5), (4, 19), (5, 6), (5, 12), (5, 16), (5, 17), (5, 19), (6, 7), (6, 16), (7, 8), (7, 13), (7, 16), (8, 9), (8, 13), (8, 20), (9, 10), (9, 20), (10, 11), (10, 20), (10, 21), (11, 18), (11, 21), (12, 13), (12, 14), (12, 16), (12, 17), (12, 18), (13, 16), (13, 18), (13, 20), (13, 21), (14, 15), (14, 17), (15, 17), (15, 19), (17, 19), (18, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [18, 19, 48], [[18, 19, 48]]⟩,
  ⟨[(0, 2)], 1, [16, 38], [[16, 18, 38]]⟩,
  ⟨[(0, 3)], 1, [46, 47], [[46, 47, 48]]⟩,
  ⟨[(0, 4)], 2, [36, 44], [[44, 45, 46], [36, 38, 45]]⟩,
  ⟨[(3, 4)], 1, [2, 3], [[2, 3, 36]]⟩,
  ⟨[(4, 5)], 1, [4, 39], [[2, 4, 39]]⟩,
  ⟨[(5, 6)], 1, [33], [[1, 4, 33]]⟩,
  ⟨[], 1, [34, 49], [[33, 34, 49]]⟩,
  ⟨[(5, 6)], 2, [35, 43], [[41, 43, 49], [35, 39, 41]]⟩,
  ⟨[(2, 7)], 2, [17, 40], [[16, 17, 37], [35, 37, 40]]⟩,
  ⟨[(1, 7)], 1, [13, 14], [[13, 14, 19]]⟩,
  ⟨[(0, 7)], 2, [10, 11], [[10, 12, 14], [11, 12, 47]]⟩,
  ⟨[(3, 7)], 2, [7, 8], [[7, 9, 11], [8, 9, 44]]⟩,
  ⟨[(5, 8)], 1, [30, 32], [[30, 32, 34]]⟩,
  ⟨[(2, 8)], 2, [31, 42], [[42, 43, 50], [31, 32, 50]]⟩,
  ⟨[(4, 8), (5, 9)], 2, [0, 5], [[5, 6, 8], [0, 3, 6]]⟩,
  ⟨[(4, 9)], 1, [28, 29], [[28, 29, 31]]⟩,
  ⟨[(5, 9)], 2, [25, 26], [[26, 27, 42], [25, 27, 29]]⟩,
  ⟨[(1, 9)], 2, [22, 24], [[23, 24, 40], [22, 23, 26]]⟩,
  ⟨[(6, 9)], 2, [15, 20], [[15, 17, 21], [20, 21, 24]]⟩,
  ⟨[(0, 8), (1, 4), (2, 7), (4, 8), (5, 9), (6, 10), (7, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 9479329, 8, 545, 140449, 271521, 16, 4257, 139502753, 4602242209],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [8], [], [7, 8], [], [], [12], [], [], [14], [], [7, 8, 12, 13, 14, 15, 16, 24, 25, 26, 27, 28, 29], [], [], [14, 16], [], [0], [], [], [0, 1], [], [3], [], [], [5], [], [5, 6], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29], [11], [0, 1, 2, 7, 8, 12, 13, 14, 15, 16, 17, 18, 24, 25, 26, 27, 28, 29], [24], [7, 8, 12, 13, 14, 15, 16, 17, 24, 25, 26, 27, 28, 29], [7, 8, 12, 13, 14, 15, 16, 24, 25, 26, 27, 29], [23], [0, 1, 2], [0, 1, 2, 7, 8, 12, 13, 14, 15, 16, 17, 18, 20, 23, 24, 25, 26, 27, 28, 29], [3, 4], [3, 4, 5, 6, 9, 10], [7, 8, 13], [7, 8, 12, 13, 14, 15, 16, 25, 27, 29], [12, 14, 15, 16, 27, 29], [12, 15], [14, 16, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29], [5, 6, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3107


open D3107
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3107
namespace Bench.D3115
namespace D3115
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 19), (1, 2), (1, 19), (2, 3), (2, 19), (2, 20), (3, 4), (3, 20), (4, 5), (4, 16), (4, 17), (4, 18), (4, 20), (5, 6), (5, 18), (6, 7), (6, 13), (6, 18), (7, 8), (7, 13), (7, 15), (8, 9), (8, 15), (9, 10), (9, 14), (9, 15), (10, 11), (10, 14), (11, 12), (11, 14), (12, 13), (12, 14), (12, 16), (12, 17), (12, 19), (13, 14), (13, 15), (13, 16), (13, 18), (14, 15), (16, 17), (16, 18), (17, 19), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [45, 46, 47], [[45, 46, 47]]⟩,
  ⟨[(0, 2)], 1, [36, 37], [[36, 37, 45]]⟩,
  ⟨[(2, 3)], 1, [35, 43], [[35, 36, 43]]⟩,
  ⟨[(1, 3)], 2, [12, 15], [[12, 13, 43], [13, 15, 46]]⟩,
  ⟨[(1, 4)], 1, [33, 40], [[33, 35, 40]]⟩,
  ⟨[(3, 4)], 2, [14, 41], [[40, 41, 44], [12, 14, 44]]⟩,
  ⟨[(3, 5)], 1, [34, 38], [[33, 34, 38]]⟩,
  ⟨[], 1, [39, 42], [[38, 39, 42]]⟩,
  ⟨[(6, 7)], 1, [22, 23], [[22, 23, 39]]⟩,
  ⟨[(3, 8)], 2, [18, 20], [[18, 19, 22], [19, 20, 41]]⟩,
  ⟨[(2, 8)], 1, [2, 3], [[2, 3, 37]]⟩,
  ⟨[(8, 9)], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(5, 8)], 2, [32], [[31, 32, 34]]⟩,
  ⟨[(2, 7), (4, 8)], 2, [11, 16], [[11, 14, 17], [16, 17, 20]]⟩,
  ⟨[(0, 8)], 1, [7, 8], [[7, 8, 47]]⟩,
  ⟨[(1, 8)], 2, [6, 9], [[6, 8, 10], [9, 10, 15]]⟩,
  ⟨[(1, 8), (5, 9)], 2, [0, 4], [[0, 3, 5], [4, 5, 7]]⟩,
  ⟨[(6, 9)], 1, [27, 28], [[27, 28, 42]]⟩,
  ⟨[(4, 10)], 2, [26, 29], [[26, 27, 30], [29, 30, 32]]⟩,
  ⟨[(3, 9), (4, 10)], 2, [21, 24], [[21, 23, 25], [24, 25, 28]]⟩,
  ⟨[(0, 8), (1, 6), (2, 6), (3, 5), (4, 7), (5, 8), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 592465, 153422417, 8718929, 4689, 8785, 16977, 8, 273],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [5], [], [5, 6], [], [], [7], [], [], [], [], [7, 8], [], [10], [], [], [10, 11], [], [15], [], [], [0], [], [], [0, 1], [], [2], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3], [5, 6, 7, 8, 9, 10, 11, 14, 16, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6, 7, 8, 9, 14, 23, 24, 25, 26, 27], [5, 6, 7, 8, 9, 14, 24, 26, 27], [14], [0, 1, 4, 15, 17, 18], [15, 17], [10, 11, 16, 20, 21], [10, 11, 16], [0, 1, 4], [23], [21], [5, 6, 7, 8, 9, 24, 27], [7, 8, 24], [5, 6, 9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3115


open D3115
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3115
namespace Bench.D3119
namespace D3119
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 17), (3, 4), (3, 16), (3, 17), (4, 5), (4, 16), (5, 6), (5, 12), (5, 16), (6, 7), (6, 12), (6, 15), (7, 8), (7, 15), (7, 20), (8, 9), (8, 20), (9, 10), (9, 18), (9, 20), (10, 11), (10, 14), (10, 18), (11, 13), (11, 14), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 17), (13, 19), (14, 15), (14, 18), (15, 18), (15, 20), (16, 17), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [20, 21, 44], [[20, 21, 44]]⟩,
  ⟨[], 1, [43, 47], [[43, 44, 47]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 47]]⟩,
  ⟨[(1, 3)], 2, [19, 22], [[22, 23, 26], [19, 21, 23]]⟩,
  ⟨[(1, 4)], 1, [24, 29], [[24, 25, 29]]⟩,
  ⟨[(2, 4)], 2, [28, 41], [[28, 29, 42], [41, 42, 43]]⟩,
  ⟨[(0, 5)], 1, [16, 18], [[16, 18, 20]]⟩,
  ⟨[(0, 5)], 2, [17, 34], [[34, 35, 41], [17, 18, 35]]⟩,
  ⟨[], 1, [33, 38], [[33, 34, 38]]⟩,
  ⟨[(4, 6)], 2, [27, 30], [[30, 31, 38], [27, 28, 31]]⟩,
  ⟨[(4, 7)], 1, [37, 39], [[33, 37, 39]]⟩,
  ⟨[(7, 8)], 1, [36, 45], [[36, 37, 45]]⟩,
  ⟨[(5, 9)], 2, [13, 15], [[14, 15, 36], [13, 14, 17]]⟩,
  ⟨[(4, 8), (7, 9)], 2, [32, 46], [[30, 32, 40], [39, 40, 46]]⟩,
  ⟨[(8, 9)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[], 2, [0, 4], [[0, 2, 5], [4, 5, 46]]⟩,
  ⟨[], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(5, 9)], 2, [6, 9], [[6, 7, 10], [9, 10, 45]]⟩,
  ⟨[(7, 9)], 2, [8, 11], [[8, 9, 12], [11, 12, 15]]⟩,
  ⟨[(0, 8), (1, 5), (2, 7), (3, 9), (4, 10), (5, 10), (6, 8), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 1229531465, 290007369, 272713, 585, 17, 38349129, 4, 2173257],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [5], [], [4], [], [], [2, 4], [], [0], [], [], [0, 1], [], [11], [], [], [19], [], [], [24], [], [], [23, 24], [], [], [22], [], [15], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [11, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [11, 18], [0, 1, 10], [0, 1, 2, 3, 4, 10, 12], [14, 15], [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [19, 20, 21, 22, 23, 24, 25, 26, 27], [20, 22], [19, 23, 24, 25, 26, 27], [19, 27], [2, 3, 4], [5, 6], [23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3119


open D3119
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3119
namespace Bench.D3120
namespace D3120
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 14), (0, 17), (1, 2), (1, 14), (2, 3), (2, 12), (2, 14), (3, 4), (3, 12), (4, 5), (4, 12), (4, 16), (5, 6), (5, 15), (5, 16), (6, 7), (6, 15), (6, 20), (7, 8), (7, 20), (8, 9), (8, 19), (8, 20), (9, 10), (9, 13), (9, 19), (10, 11), (10, 13), (10, 18), (11, 17), (11, 18), (12, 14), (12, 16), (12, 17), (12, 18), (13, 16), (13, 18), (13, 19), (14, 17), (15, 16), (15, 19), (15, 20), (16, 18), (16, 19), (17, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 31], [[1, 3, 31]]⟩,
  ⟨[(0, 1)], 1, [2, 40], [[2, 3, 40]]⟩,
  ⟨[], 1, [33, 35], [[33, 35, 40]]⟩,
  ⟨[(0, 2)], 2, [32, 36], [[35, 36, 46], [31, 32, 46]]⟩,
  ⟨[], 1, [34, 44], [[34, 36, 44]]⟩,
  ⟨[(2, 4)], 1, [28, 30], [[28, 30, 32]]⟩,
  ⟨[(2, 4)], 2, [29, 37], [[29, 30, 38], [37, 38, 44]]⟩,
  ⟨[(4, 5)], 1, [25, 26], [[25, 26, 29]]⟩,
  ⟨[(4, 5)], 2, [27, 45], [[37, 39, 45], [26, 27, 39]]⟩,
  ⟨[(3, 6)], 1, [12, 13], [[12, 13, 34]]⟩,
  ⟨[(6, 7)], 1, [9, 10], [[9, 10, 12]]⟩,
  ⟨[(0, 7)], 2, [6, 8], [[7, 8, 33], [6, 7, 10]]⟩,
  ⟨[(1, 7)], 2, [0, 4], [[4, 5, 8], [0, 2, 5]]⟩,
  ⟨[(6, 8)], 1, [11, 16], [[11, 13, 16]]⟩,
  ⟨[(3, 8)], 2, [15, 42], [[41, 42, 45], [15, 16, 41]]⟩,
  ⟨[], 1, [43, 47], [[42, 43, 47]]⟩,
  ⟨[(5, 9)], 2, [22, 24], [[23, 24, 47], [22, 23, 27]]⟩,
  ⟨[(5, 9), (8, 10)], 2, [14, 19], [[14, 15, 18], [18, 19, 43]]⟩,
  ⟨[(8, 9)], 2, [17, 20], [[20, 21, 24], [17, 19, 21]]⟩,
  ⟨[(0, 7), (1, 6), (2, 6), (3, 7), (4, 7), (5, 8), (6, 9), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 72501841, 4, 35409, 8785, 8, 1112689233, 9587281, 543313],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [11], [], [], [10, 11], [], [13], [], [13, 14], [], [], [], [9], [], [2], [], [], [1], [], [], [0, 1], [], [], [5], [], [18], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [21], [10, 11, 12], [13, 14, 15], [10, 11, 12, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17], [18, 19], [5, 17], [26], [8, 9], [0, 1, 2, 3, 4, 6], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 18, 19, 20], [0, 1, 2, 3, 4, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26], [0, 1, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3120


open D3120
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3120
noncomputable def D2929seed1_0 := weave 18 Bench.D2929.init Bench.D3097.init
noncomputable def D2929seed1_1 := weave 18 Bench.D3105.init Bench.D3106.init
noncomputable def D2929seed1_2 := weave 18 Bench.D3107.init Bench.D3115.init
noncomputable def D2929seed1_3 := weave 18 Bench.D3119.init Bench.D3120.init
noncomputable def D2929seed2_0 := weave 19 D2929seed1_0 D2929seed1_1
noncomputable def D2929seed2_1 := weave 19 D2929seed1_2 D2929seed1_3
noncomputable def D2929seed3_0 := weave 20 D2929seed2_0 D2929seed2_1
theorem D2929v0 : Verified Wide12x3.dims Wide12x3.wires D2929seed3_0 0 D2929seed3_0 := start _ _ _
theorem D2929ck8 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 8 D2929seed3_0 = true := by decide +kernel
theorem D2929v8 : Verified Wide12x3.dims Wide12x3.wires D2929seed3_0 8 (validMask Wide12x3.dims) := chunk_verified (n:=8) Wide12x3.good Wide12x3.perm D2929v0 D2929ck8
theorem D2929split3_0 : Full Wide12x2.dims Wide12x2.wires D2929seed2_0 8 ∧ Full Wide12x2.dims Wide12x2.wires D2929seed2_1 8 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D2929v8
theorem D2929split2_0 : Full Wide12x1.dims Wide12x1.wires D2929seed1_0 8 ∧ Full Wide12x1.dims Wide12x1.wires D2929seed1_1 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2929split3_0.1
theorem D2929split2_1 : Full Wide12x1.dims Wide12x1.wires D2929seed1_2 8 ∧ Full Wide12x1.dims Wide12x1.wires D2929seed1_3 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2929split3_0.2
theorem D2929split1_0 : Full gs net Bench.D2929.init 8 ∧ Full gs net Bench.D3097.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2929split2_0.1
theorem D2929split1_1 : Full gs net Bench.D3105.init 8 ∧ Full gs net Bench.D3106.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2929split2_0.2
theorem D2929split1_2 : Full gs net Bench.D3107.init 8 ∧ Full gs net Bench.D3115.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2929split2_1.1
theorem D2929split1_3 : Full gs net Bench.D3119.init 8 ∧ Full gs net Bench.D3120.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2929split2_1.2
theorem Bench.D2929.result : Certified Bench.D2929.D2929.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2929.program_ok routing D2929split1_0.1
#print axioms Bench.D2929.result
theorem Bench.D3097.result : Certified Bench.D3097.D3097.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3097.program_ok routing D2929split1_0.2
#print axioms Bench.D3097.result
theorem Bench.D3105.result : Certified Bench.D3105.D3105.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3105.program_ok routing D2929split1_1.1
#print axioms Bench.D3105.result
theorem Bench.D3106.result : Certified Bench.D3106.D3106.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3106.program_ok routing D2929split1_1.2
#print axioms Bench.D3106.result
theorem Bench.D3107.result : Certified Bench.D3107.D3107.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3107.program_ok routing D2929split1_2.1
#print axioms Bench.D3107.result
theorem Bench.D3115.result : Certified Bench.D3115.D3115.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3115.program_ok routing D2929split1_2.2
#print axioms Bench.D3115.result
theorem Bench.D3119.result : Certified Bench.D3119.D3119.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3119.program_ok routing D2929split1_3.1
#print axioms Bench.D3119.result
theorem Bench.D3120.result : Certified Bench.D3120.D3120.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3120.program_ok routing D2929split1_3.2
#print axioms Bench.D3120.result
