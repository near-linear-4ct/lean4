import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D7288
namespace D7288
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 12), (0, 13), (0, 16), (1, 2), (1, 16), (2, 3), (2, 16), (2, 18), (3, 4), (3, 18), (3, 19), (4, 5), (4, 19), (4, 22), (5, 6), (5, 21), (5, 22), (6, 7), (6, 20), (6, 21), (7, 8), (7, 20), (8, 9), (8, 12), (8, 14), (8, 20), (9, 10), (9, 14), (9, 15), (10, 11), (10, 15), (11, 13), (11, 15), (12, 13), (12, 14), (12, 16), (12, 17), (12, 18), (12, 19), (12, 20), (13, 14), (13, 15), (14, 15), (16, 18), (17, 19), (17, 20), (17, 21), (17, 22), (18, 19), (19, 22), (20, 21), (21, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 40, 46], [[38, 40, 46]]⟩,
  ⟨[], 1, [49, 51], [[46, 49, 51]]⟩,
  ⟨[(1, 3)], 1, [39, 50], [[39, 40, 50]]⟩,
  ⟨[(1, 4)], 1, [14, 15], [[14, 15, 51]]⟩,
  ⟨[(1, 5)], 2, [10, 11], [[11, 12, 50], [10, 12, 14]]⟩,
  ⟨[(3, 5)], 1, [37, 45], [[37, 39, 45]]⟩,
  ⟨[], 1, [8, 9], [[8, 9, 45]]⟩,
  ⟨[(6, 7)], 1, [5, 6], [[5, 6, 8]]⟩,
  ⟨[(5, 7)], 2, [0, 2], [[0, 4, 6], [2, 4, 37]]⟩,
  ⟨[(0, 8)], 1, [41, 47], [[38, 41, 47]]⟩,
  ⟨[(2, 8)], 2, [52, 53], [[47, 48, 52], [48, 49, 53]]⟩,
  ⟨[(3, 8), (6, 9)], 2, [7], [[7, 9, 11]]⟩,
  ⟨[(1, 7), (6, 8)], 2, [13, 17], [[17, 18, 53], [13, 15, 18]]⟩,
  ⟨[(3, 7)], 2, [16, 20], [[20, 21, 52], [16, 17, 21]]⟩,
  ⟨[(2, 8)], 1, [25, 27], [[25, 27, 41]]⟩,
  ⟨[(8, 9)], 1, [26, 36], [[25, 26, 36]]⟩,
  ⟨[(0, 9)], 2, [3, 42], [[2, 3, 35], [35, 36, 42]]⟩,
  ⟨[(9, 10)], 1, [33], [[1, 3, 33]]⟩,
  ⟨[], 2, [34, 44], [[42, 43, 44], [33, 34, 43]]⟩,
  ⟨[(0, 9)], 2, [24, 30], [[29, 30, 44], [24, 26, 29]]⟩,
  ⟨[(0, 9)], 2, [28, 31], [[31, 32, 34], [28, 30, 32]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [19, 22], [[22, 23, 27], [19, 20, 23]]⟩,
  ⟨[(0, 1), (1, 5), (2, 6), (3, 4), (5, 7), (6, 9), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 71902369, 1095312545, 16, 274877906948, 545, 4257, 1123489, 140449, 33953],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [], [], [21], [], [21, 23], [], [], [17], [], [], [27], [], [], [], [16], [], [], [14], [], [1], [], [0, 1, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [0, 1], [], [5], [], [], [3], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [2, 3], [9], [0, 1, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [22], [], [21, 22, 23, 24, 25], [17, 21, 22, 23, 24, 25, 26, 29], [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [4, 5], [21, 23, 24], [17, 21, 22, 23, 24, 25, 26, 29, 31], [13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [15, 16, 17, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [17, 26], [27, 28], [13, 14], [15, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7288


open D7288
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7288
namespace Bench.D7290
namespace D7290
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 19), (0, 22), (1, 2), (1, 18), (1, 19), (2, 3), (2, 18), (3, 4), (3, 12), (3, 14), (3, 18), (4, 5), (4, 14), (4, 15), (5, 6), (5, 15), (6, 7), (6, 13), (6, 15), (7, 8), (7, 12), (7, 13), (7, 16), (8, 9), (8, 16), (9, 10), (9, 16), (9, 20), (10, 11), (10, 20), (10, 21), (11, 21), (11, 22), (12, 13), (12, 14), (12, 16), (12, 17), (12, 18), (12, 19), (12, 20), (13, 14), (13, 15), (14, 15), (16, 20), (17, 19), (17, 20), (17, 21), (17, 22), (18, 19), (19, 22), (20, 21), (21, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 34], [[1, 3, 34]]⟩,
  ⟨[], 1, [33, 53], [[33, 34, 53]]⟩,
  ⟨[(0, 2)], 1, [2, 51], [[2, 3, 51]]⟩,
  ⟨[(0, 2)], 2, [46, 48], [[48, 49, 53], [46, 49, 51]]⟩,
  ⟨[(1, 3)], 1, [30, 32], [[30, 32, 33]]⟩,
  ⟨[(1, 3)], 2, [31, 47], [[31, 32, 52], [47, 48, 52]]⟩,
  ⟨[(2, 3)], 2, [40, 41], [[38, 40, 46], [38, 41, 47]]⟩,
  ⟨[(0, 4)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[(3, 4)], 2, [5, 39], [[5, 6, 50], [39, 40, 50]]⟩,
  ⟨[(0, 5)], 1, [37, 45], [[37, 41, 45]]⟩,
  ⟨[(2, 5)], 2, [27, 28], [[28, 29, 45], [27, 29, 31]]⟩,
  ⟨[(0, 6)], 1, [10, 12], [[10, 12, 39]]⟩,
  ⟨[(6, 7)], 1, [11, 36], [[10, 11, 36]]⟩,
  ⟨[], 1, [35, 42], [[35, 36, 42]]⟩,
  ⟨[(2, 9)], 2, [23, 24], [[22, 24, 37], [22, 23, 35]]⟩,
  ⟨[(7, 9)], 1, [9, 14], [[9, 11, 14]]⟩,
  ⟨[(2, 9)], 2, [15, 43], [[14, 15, 44], [42, 43, 44]]⟩,
  ⟨[(8, 9)], 2, [18, 20], [[18, 19, 23], [19, 20, 43]]⟩,
  ⟨[(8, 9)], 2, [13, 16], [[13, 15, 17], [16, 17, 20]]⟩,
  ⟨[(4, 9), (6, 10)], 2, [4, 7], [[7, 8, 12], [4, 5, 8]]⟩,
  ⟨[(0, 9), (7, 10)], 2, [21, 25], [[25, 26, 28], [21, 24, 26]]⟩,
  ⟨[(0, 3), (1, 3), (2, 7), (3, 7), (5, 6), (6, 8), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1169, 598673, 2193, 33425, 17113745, 274877908113, 33, 4, 572859025, 4465173137, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [], [], [21], [], [3], [], [], [], [2, 3], [], [10], [], [], [4], [], [], [4, 5], [], [4, 5, 6, 7, 8, 9, 10, 12, 13, 14], [6], [], [], [1], [], [0, 1], [], [], [17], [], [26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [4, 5, 7, 8, 9, 10, 13, 14], [14], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [], [2, 3, 15], [2, 3, 15, 19, 20, 21], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18], [4, 5, 7, 8, 9, 10], [4, 5, 7], [8, 10], [0, 1, 16], [2, 3, 15, 19, 20, 21, 22], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 23], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 23, 24, 25], [2, 3, 15, 19, 20, 21, 22, 28, 29], [19, 21], [29], [17, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7290


open D7290
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7290
namespace Bench.D7297
namespace D7297
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 16), (1, 2), (1, 12), (2, 3), (2, 12), (2, 13), (3, 4), (3, 13), (4, 5), (4, 13), (4, 14), (5, 6), (5, 14), (5, 20), (6, 7), (6, 15), (6, 19), (6, 20), (7, 8), (7, 19), (8, 9), (8, 18), (8, 19), (9, 10), (9, 18), (10, 11), (10, 16), (10, 18), (11, 16), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 20), (13, 14), (14, 20), (15, 17), (15, 19), (15, 20), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 31], [[1, 3, 31]]⟩,
  ⟨[], 1, [28, 29], [[28, 29, 31]]⟩,
  ⟨[], 1, [30, 44], [[29, 30, 44]]⟩,
  ⟨[], 1, [43, 45], [[43, 44, 45]]⟩,
  ⟨[(0, 4)], 2, [2, 36], [[2, 3, 35], [35, 36, 43]]⟩,
  ⟨[], 1, [34, 40], [[34, 36, 40]]⟩,
  ⟨[(0, 4)], 2, [41, 47], [[40, 41, 46], [45, 46, 47]]⟩,
  ⟨[(4, 5)], 1, [18, 19], [[18, 19, 41]]⟩,
  ⟨[(0, 6)], 2, [20, 37], [[18, 20, 42], [34, 37, 42]]⟩,
  ⟨[(4, 6)], 1, [24, 25], [[24, 25, 47]]⟩,
  ⟨[(2, 7)], 2, [23, 26], [[26, 27, 30], [23, 24, 27]]⟩,
  ⟨[(0, 6), (2, 7)], 2, [17, 21], [[17, 19, 22], [21, 22, 25]]⟩,
  ⟨[(4, 7)], 1, [33, 39], [[33, 37, 39]]⟩,
  ⟨[(5, 7)], 2, [14, 15], [[15, 16, 39], [14, 16, 20]]⟩,
  ⟨[(5, 8)], 1, [32, 38], [[32, 33, 38]]⟩,
  ⟨[(5, 8)], 2, [11, 12], [[12, 13, 38], [11, 13, 15]]⟩,
  ⟨[(5, 9)], 1, [7, 8], [[7, 8, 32]]⟩,
  ⟨[(3, 10)], 2, [0, 4], [[4, 5, 7], [0, 2, 5]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [6, 9], [[6, 8, 10], [9, 10, 12]]⟩,
  ⟨[(0, 3), (1, 5), (2, 9), (3, 10), (4, 8), (5, 7), (7, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 273, 8785, 281169, 8, 68719476740, 19024465, 543313, 68177],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [3], [], [2, 3], [], [], [0], [], [0, 1], [], [], [6], [], [], [], [], [9], [], [11], [], [], [11, 12], [], [14], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [2, 3, 4], [0, 1, 2, 3, 4, 5, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17], [22], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10], [0, 1, 5], [6, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 21], [18], [9, 16], [22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 18, 19, 21], [11, 12, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7297


open D7297
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7297
namespace Bench.D7298
namespace D7298
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 15), (1, 2), (1, 12), (2, 3), (2, 12), (2, 14), (3, 4), (3, 14), (4, 5), (4, 13), (4, 14), (5, 6), (5, 13), (5, 18), (6, 7), (6, 18), (6, 19), (7, 8), (7, 19), (7, 20), (8, 9), (8, 20), (9, 10), (9, 16), (9, 20), (10, 11), (10, 15), (10, 16), (11, 15), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 18), (15, 16), (16, 17), (16, 20), (17, 18), (17, 19), (17, 20), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [17, 19, 21], [[17, 19, 21]]⟩,
  ⟨[(1, 2)], 1, [18, 46], [[18, 19, 46]]⟩,
  ⟨[(1, 3)], 1, [22, 47], [[21, 22, 47]]⟩,
  ⟨[(1, 3)], 2, [43, 45], [[43, 44, 46], [44, 45, 47]]⟩,
  ⟨[(3, 4)], 1, [36, 37], [[36, 37, 43]]⟩,
  ⟨[(3, 5)], 2, [35, 42], [[35, 36, 41], [41, 42, 45]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 42]]⟩,
  ⟨[(4, 6)], 1, [34, 40], [[34, 35, 40]]⟩,
  ⟨[(5, 6)], 2, [25, 29], [[29, 30, 40], [25, 26, 30]]⟩,
  ⟨[(1, 6), (4, 7)], 2, [20, 23], [[23, 24, 27], [20, 22, 24]]⟩,
  ⟨[(4, 7)], 1, [28, 31], [[28, 29, 31]]⟩,
  ⟨[], 1, [3], [[1, 3, 31]]⟩,
  ⟨[(5, 7)], 2, [2], [[2, 3, 34]]⟩,
  ⟨[(2, 7)], 1, [14, 16], [[14, 16, 18]]⟩,
  ⟨[(3, 7)], 2, [15, 32], [[15, 16, 39], [32, 37, 39]]⟩,
  ⟨[(7, 8)], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(7, 8)], 2, [13, 33], [[12, 13, 38], [32, 33, 38]]⟩,
  ⟨[(8, 9)], 1, [9, 10], [[9, 10, 13]]⟩,
  ⟨[(8, 9)], 2, [6, 7], [[6, 8, 10], [7, 8, 33]]⟩,
  ⟨[(2, 9)], 2, [0, 4], [[0, 2, 5], [4, 5, 7]]⟩,
  ⟨[(0, 9), (1, 10), (3, 8), (4, 7), (5, 8), (6, 9), (7, 9), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 4689, 273, 8, 76696145, 68719476740, 68177, 543313, 4344401],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [0], [], [0, 1], [], [], [2], [], [], [2, 4], [], [7], [], [], [10], [], [], [27], [], [], [15], [], [], [14, 15], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6], [0, 1, 3], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [2, 4, 5], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 19, 21, 22, 23, 24, 25, 26, 27], [14, 15, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 22, 23, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 22, 23, 24, 25, 26, 27], [10, 26], [25, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7298


open D7298
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7298
namespace Bench.D7299
namespace D7299
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 14), (0, 15), (0, 20), (1, 2), (1, 20), (2, 3), (2, 19), (2, 20), (3, 4), (3, 19), (4, 5), (4, 17), (4, 19), (5, 6), (5, 17), (5, 18), (6, 7), (6, 18), (7, 8), (7, 12), (7, 18), (8, 9), (8, 12), (9, 10), (9, 12), (9, 16), (10, 11), (10, 16), (11, 15), (11, 16), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 17), (13, 19), (13, 20), (14, 15), (14, 20), (15, 16), (17, 18), (17, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 30], [[1, 3, 30]]⟩,
  ⟨[(0, 1)], 1, [2, 42], [[2, 3, 42]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 42]]⟩,
  ⟨[(0, 2)], 2, [31, 35], [[34, 35, 44], [30, 31, 44]]⟩,
  ⟨[(0, 3)], 1, [32, 38], [[32, 33, 38]]⟩,
  ⟨[(1, 3)], 2, [4, 41], [[38, 41, 43], [2, 4, 43]]⟩,
  ⟨[(3, 4)], 1, [0, 6], [[0, 4, 6]]⟩,
  ⟨[(3, 5)], 1, [40, 47], [[40, 41, 47]]⟩,
  ⟨[(3, 5)], 2, [5, 8], [[8, 9, 47], [5, 6, 9]]⟩,
  ⟨[(1, 5), (3, 6)], 2, [36, 46], [[39, 40, 46], [32, 36, 39]]⟩,
  ⟨[], 1, [13, 14], [[13, 14, 46]]⟩,
  ⟨[(3, 6)], 2, [7, 10], [[10, 11, 14], [7, 8, 11]]⟩,
  ⟨[(5, 7)], 1, [37, 45], [[36, 37, 45]]⟩,
  ⟨[(3, 7)], 2, [12, 17], [[16, 17, 45], [12, 13, 16]]⟩,
  ⟨[(0, 8)], 1, [26, 27], [[26, 27, 35]]⟩,
  ⟨[(2, 8)], 2, [25, 28], [[25, 27, 29], [28, 29, 31]]⟩,
  ⟨[(3, 9)], 1, [21, 22], [[21, 22, 37]]⟩,
  ⟨[(0, 9)], 2, [15, 18], [[15, 17, 19], [18, 19, 22]]⟩,
  ⟨[(0, 9), (2, 10)], 2, [20, 23], [[20, 21, 24], [23, 24, 26]]⟩,
  ⟨[(0, 4), (2, 6), (3, 5), (4, 7), (5, 7), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2397345, 4297364641, 4, 8, 143955105, 9377, 136353, 289, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [19], [], [], [17, 19], [], [12], [], [], [11, 12], [], [9], [], [], [2], [], [], [2, 3], [], [0], [], [0, 1], [], [], [5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [5, 6], [], [2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26], [0, 1, 7], [2, 3, 4, 8, 9, 10], [2, 3, 4], [2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [2, 3, 4, 8, 9, 10, 15], [2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15], [2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [26], [21], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26], [8, 9], [11, 12, 13], [16, 17, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7299


open D7299
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7299
namespace Bench.D7309
namespace D7309
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (0, 17), (1, 2), (1, 17), (1, 21), (2, 3), (2, 21), (3, 4), (3, 16), (3, 21), (4, 5), (4, 13), (4, 16), (4, 19), (5, 6), (5, 19), (5, 20), (6, 7), (6, 20), (7, 8), (7, 15), (7, 20), (8, 9), (8, 15), (8, 18), (9, 10), (9, 18), (10, 11), (10, 12), (10, 18), (11, 12), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 16), (13, 19), (14, 15), (14, 19), (14, 20), (15, 18), (15, 20), (16, 17), (16, 21), (17, 21), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 36, 40], [[33, 36, 40]]⟩,
  ⟨[(1, 2)], 1, [37, 47], [[36, 37, 47]]⟩,
  ⟨[], 1, [48, 49], [[47, 48, 49]]⟩,
  ⟨[(1, 4)], 1, [13, 14], [[13, 14, 40]]⟩,
  ⟨[(3, 4)], 2, [9, 11], [[9, 10, 14], [10, 11, 48]]⟩,
  ⟨[(3, 5)], 1, [15, 41], [[13, 15, 41]]⟩,
  ⟨[(0, 5)], 2, [34, 43], [[39, 41, 43], [33, 34, 39]]⟩,
  ⟨[(1, 6)], 1, [5, 6], [[5, 6, 49]]⟩,
  ⟨[(3, 6)], 2, [4, 7], [[4, 6, 8], [7, 8, 11]]⟩,
  ⟨[(1, 7)], 1, [44, 50], [[43, 44, 50]]⟩,
  ⟨[(5, 8)], 2, [35, 46], [[42, 44, 46], [34, 35, 42]]⟩,
  ⟨[(0, 7), (5, 8)], 2, [12, 18], [[17, 18, 50], [12, 15, 17]]⟩,
  ⟨[(2, 7), (3, 8)], 2, [0, 2], [[2, 3, 37], [0, 3, 5]]⟩,
  ⟨[(3, 8)], 1, [16, 20], [[16, 18, 20]]⟩,
  ⟨[(5, 8)], 2, [19, 22], [[19, 20, 23], [22, 23, 46]]⟩,
  ⟨[(0, 9)], 1, [38, 45], [[35, 38, 45]]⟩,
  ⟨[(0, 9)], 2, [21, 26], [[25, 26, 45], [21, 22, 25]]⟩,
  ⟨[(3, 10)], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(0, 9)], 2, [29, 31], [[29, 30, 32], [30, 31, 38]]⟩,
  ⟨[(3, 9)], 2, [24, 27], [[27, 28, 31], [24, 26, 28]]⟩,
  ⟨[(0, 7), (1, 6), (2, 6), (3, 4), (4, 6), (6, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8849, 17179869188, 4788881, 1169, 8, 69800593, 33425, 266897, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [12], [], [], [18], [], [], [18, 19], [], [], [24], [], [], [14], [], [], [10], [], [], [8, 10], [], [6], [], [], [1], [], [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [11, 12, 18, 19, 20, 24, 25, 26, 27, 28, 29], [], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [11, 12, 18, 19, 20, 25, 27, 28], [11], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [11, 12, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29], [24, 26], [23], [8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [11, 12, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [5, 6], [8, 9, 10], [12, 18, 19, 20, 25, 27], [18, 19, 25], [12, 20], [13, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7309


open D7309
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7309
namespace Bench.D7310
namespace D7310
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (0, 21), (1, 2), (1, 21), (2, 3), (2, 12), (2, 21), (3, 4), (3, 12), (3, 14), (4, 5), (4, 14), (5, 6), (5, 13), (5, 14), (6, 7), (6, 13), (7, 8), (7, 13), (7, 18), (8, 9), (8, 18), (9, 10), (9, 18), (9, 19), (10, 11), (10, 19), (11, 16), (11, 17), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 21), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (15, 16), (15, 20), (15, 21), (16, 17), (16, 20), (17, 18), (17, 19), (18, 19), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 36, 44], [[35, 36, 44]]⟩,
  ⟨[(1, 2)], 1, [7, 8], [[7, 8, 36]]⟩,
  ⟨[(2, 3)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(0, 4)], 1, [33, 38], [[33, 35, 38]]⟩,
  ⟨[(0, 5)], 2, [11, 37], [[10, 11, 34], [33, 34, 37]]⟩,
  ⟨[(1, 5)], 1, [43, 50], [[43, 44, 50]]⟩,
  ⟨[(0, 6)], 2, [39, 46], [[38, 39, 42], [42, 43, 46]]⟩,
  ⟨[], 1, [29, 32], [[29, 32, 46]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(0, 6)], 2, [3], [[2, 3, 50]]⟩,
  ⟨[(0, 6)], 2, [30, 40], [[39, 40, 45], [29, 30, 45]]⟩,
  ⟨[(4, 6)], 1, [9, 13], [[9, 11, 13]]⟩,
  ⟨[(1, 6)], 2, [12, 15], [[15, 16, 37], [12, 13, 16]]⟩,
  ⟨[(0, 6), (2, 7)], 2, [0, 4], [[4, 5, 8], [0, 3, 5]]⟩,
  ⟨[(5, 7)], 1, [31, 48], [[30, 31, 48]]⟩,
  ⟨[(4, 7)], 2, [41, 49], [[47, 48, 49], [40, 41, 47]]⟩,
  ⟨[(4, 8)], 1, [27, 28], [[27, 28, 31]]⟩,
  ⟨[(4, 8)], 2, [24, 25], [[24, 26, 28], [25, 26, 49]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 25]]⟩,
  ⟨[(7, 9)], 2, [19, 20], [[20, 21, 41], [19, 21, 23]]⟩,
  ⟨[(2, 9)], 2, [14, 17], [[17, 18, 20], [14, 15, 18]]⟩,
  ⟨[(0, 6), (1, 5), (2, 3), (3, 5), (4, 6), (5, 9), (6, 10), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 37457, 2129, 34359738513, 692736593, 1229607505, 2249297, 71979601, 4, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [12], [], [], [11, 12], [], [27], [], [], [15], [], [], [14, 15], [], [1], [], [0, 1], [], [], [3], [], [3, 4], [], [], [5], [], [], [5, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [13, 14, 15, 24, 25, 27], [24, 27], [], [11, 12, 28], [13, 14, 15], [13, 14, 15, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 2], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 21, 24, 25, 26, 27], [11, 12, 18, 23, 28, 29], [11, 12, 28, 29], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29], [3, 4, 5, 6, 7, 8, 10], [5, 7, 10], [3, 4, 6], [18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7310


open D7310
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7310
namespace Bench.D7311
namespace D7311
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 17), (1, 20), (2, 3), (2, 17), (3, 4), (3, 12), (3, 17), (4, 5), (4, 12), (5, 6), (5, 12), (5, 18), (6, 7), (6, 18), (7, 8), (7, 18), (7, 21), (8, 9), (8, 21), (9, 10), (9, 19), (9, 21), (10, 11), (10, 14), (10, 15), (10, 19), (11, 15), (11, 16), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 18), (13, 19), (13, 21), (14, 15), (14, 19), (15, 16), (16, 17), (16, 20), (17, 20), (18, 21), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [26, 28, 30], [[26, 28, 30]]⟩,
  ⟨[(1, 2)], 1, [27, 43], [[27, 28, 43]]⟩,
  ⟨[(1, 3)], 1, [31, 45], [[30, 31, 45]]⟩,
  ⟨[(1, 3)], 2, [34, 36], [[34, 35, 43], [35, 36, 45]]⟩,
  ⟨[(2, 4)], 1, [29, 44], [[27, 29, 44]]⟩,
  ⟨[(3, 4)], 2, [33, 41], [[33, 34, 39], [39, 41, 44]]⟩,
  ⟨[(3, 5)], 1, [23, 24], [[23, 24, 29]]⟩,
  ⟨[(3, 5)], 2, [25, 42], [[24, 25, 50], [41, 42, 50]]⟩,
  ⟨[(2, 6)], 1, [37, 46], [[36, 37, 46]]⟩,
  ⟨[(1, 6)], 2, [32, 48], [[31, 32, 47], [46, 47, 48]]⟩,
  ⟨[(2, 6), (4, 7)], 2, [38, 49], [[40, 42, 49], [33, 38, 40]]⟩,
  ⟨[], 1, [19, 20], [[19, 20, 49]]⟩,
  ⟨[(5, 7)], 2, [18, 21], [[18, 20, 22], [21, 22, 25]]⟩,
  ⟨[(2, 8)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(4, 7)], 2, [0, 4], [[0, 2, 5], [4, 5, 48]]⟩,
  ⟨[(1, 8)], 1, [9, 10], [[9, 10, 37]]⟩,
  ⟨[(1, 8)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(1, 9)], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(6, 9)], 2, [11, 15], [[14, 15, 38], [11, 12, 14]]⟩,
  ⟨[(5, 9)], 2, [13, 16], [[13, 15, 17], [16, 17, 19]]⟩,
  ⟨[(0, 7), (1, 8), (2, 8), (3, 6), (4, 5), (5, 9), (6, 10), (7, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 8589935177, 145041737, 279259465, 2225416521, 17, 35145, 19212617, 4, 1124681],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [8], [], [5], [], [], [5, 6], [], [4], [], [3, 4], [], [], [0], [], [0, 1], [], [], [11], [], [], [11, 12], [], [], [], [21], [29], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [0, 1, 2, 3, 4, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 28], [0, 1, 2, 3, 4, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [5, 6, 7], [2, 3, 4], [0, 1, 2, 3, 4, 11, 12, 13, 14, 15, 19, 20, 21, 23, 24], [2, 3, 4, 15], [0, 1, 2, 3, 4, 11, 12, 13, 14, 15, 19, 20], [0, 1, 2, 3, 4, 13, 14, 15], [28], [21, 24], [27, 29], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [8, 9], [0, 1, 13], [11, 12, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7311


open D7311
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7311
noncomputable def D7288seed1_0 := weave 18 Bench.D7288.init Bench.D7290.init
noncomputable def D7288seed1_1 := weave 18 Bench.D7297.init Bench.D7298.init
noncomputable def D7288seed1_2 := weave 18 Bench.D7299.init Bench.D7309.init
noncomputable def D7288seed1_3 := weave 18 Bench.D7310.init Bench.D7311.init
noncomputable def D7288seed2_0 := weave 19 D7288seed1_0 D7288seed1_1
noncomputable def D7288seed2_1 := weave 19 D7288seed1_2 D7288seed1_3
noncomputable def D7288seed3_0 := weave 20 D7288seed2_0 D7288seed2_1
theorem D7288v0 : Verified Wide12x3.dims Wide12x3.wires D7288seed3_0 0 D7288seed3_0 := start _ _ _
theorem D7288ck7 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 7 D7288seed3_0 = true := by decide +kernel
theorem D7288v7 : Verified Wide12x3.dims Wide12x3.wires D7288seed3_0 7 (validMask Wide12x3.dims) := chunk_verified (n:=7) Wide12x3.good Wide12x3.perm D7288v0 D7288ck7
theorem D7288split3_0 : Full Wide12x2.dims Wide12x2.wires D7288seed2_0 7 ∧ Full Wide12x2.dims Wide12x2.wires D7288seed2_1 7 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D7288v7
theorem D7288split2_0 : Full Wide12x1.dims Wide12x1.wires D7288seed1_0 7 ∧ Full Wide12x1.dims Wide12x1.wires D7288seed1_1 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D7288split3_0.1
theorem D7288split2_1 : Full Wide12x1.dims Wide12x1.wires D7288seed1_2 7 ∧ Full Wide12x1.dims Wide12x1.wires D7288seed1_3 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D7288split3_0.2
theorem D7288split1_0 : Full gs net Bench.D7288.init 7 ∧ Full gs net Bench.D7290.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D7288split2_0.1
theorem D7288split1_1 : Full gs net Bench.D7297.init 7 ∧ Full gs net Bench.D7298.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D7288split2_0.2
theorem D7288split1_2 : Full gs net Bench.D7299.init 7 ∧ Full gs net Bench.D7309.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D7288split2_1.1
theorem D7288split1_3 : Full gs net Bench.D7310.init 7 ∧ Full gs net Bench.D7311.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D7288split2_1.2
theorem Bench.D7288.result : Certified Bench.D7288.D7288.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7288.program_ok routing D7288split1_0.1
#print axioms Bench.D7288.result
theorem Bench.D7290.result : Certified Bench.D7290.D7290.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7290.program_ok routing D7288split1_0.2
#print axioms Bench.D7290.result
theorem Bench.D7297.result : Certified Bench.D7297.D7297.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7297.program_ok routing D7288split1_1.1
#print axioms Bench.D7297.result
theorem Bench.D7298.result : Certified Bench.D7298.D7298.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7298.program_ok routing D7288split1_1.2
#print axioms Bench.D7298.result
theorem Bench.D7299.result : Certified Bench.D7299.D7299.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7299.program_ok routing D7288split1_2.1
#print axioms Bench.D7299.result
theorem Bench.D7309.result : Certified Bench.D7309.D7309.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7309.program_ok routing D7288split1_2.2
#print axioms Bench.D7309.result
theorem Bench.D7310.result : Certified Bench.D7310.D7310.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7310.program_ok routing D7288split1_3.1
#print axioms Bench.D7310.result
theorem Bench.D7311.result : Certified Bench.D7311.D7311.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7311.program_ok routing D7288split1_3.2
#print axioms Bench.D7311.result
