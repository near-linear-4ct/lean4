import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D5491
namespace D5491
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 16), (1, 2), (1, 16), (1, 17), (2, 3), (2, 17), (2, 18), (3, 4), (3, 18), (4, 5), (4, 18), (4, 19), (5, 6), (5, 19), (6, 7), (6, 12), (6, 13), (6, 19), (7, 8), (7, 13), (8, 9), (8, 13), (8, 14), (9, 10), (9, 14), (9, 15), (9, 20), (10, 11), (10, 20), (11, 16), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (14, 15), (15, 16), (15, 20), (16, 17), (16, 20), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [22, 24, 26], [[22, 24, 26]]⟩,
  ⟨[], 1, [27, 41], [[26, 27, 41]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 41]]⟩,
  ⟨[(1, 4)], 2, [23, 33], [[33, 34, 40], [23, 24, 40]]⟩,
  ⟨[(2, 4)], 1, [28, 43], [[27, 28, 43]]⟩,
  ⟨[], 1, [42, 45], [[42, 43, 45]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 45]]⟩,
  ⟨[(4, 6)], 2, [25, 29], [[25, 28, 30], [29, 30, 32]]⟩,
  ⟨[(1, 6), (5, 7)], 2, [36], [[35, 36, 42]]⟩,
  ⟨[(4, 6)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(4, 6)], 1, [37, 44], [[36, 37, 44]]⟩,
  ⟨[(4, 6)], 2, [0, 5], [[4, 5, 44], [0, 2, 4]]⟩,
  ⟨[(3, 7)], 1, [20, 21], [[20, 21, 23]]⟩,
  ⟨[(2, 7)], 2, [16, 17], [[16, 18, 21], [17, 18, 33]]⟩,
  ⟨[(4, 8)], 1, [38, 46], [[37, 38, 46]]⟩,
  ⟨[(4, 9)], 2, [19, 47], [[38, 39, 47], [17, 19, 39]]⟩,
  ⟨[(3, 8), (4, 9)], 2, [3, 8], [[3, 5, 7], [7, 8, 46]]⟩,
  ⟨[(4, 9)], 1, [12, 13], [[12, 13, 47]]⟩,
  ⟨[(3, 9)], 2, [11, 14], [[11, 13, 15], [14, 15, 19]]⟩,
  ⟨[(3, 9), (4, 10)], 2, [6, 9], [[9, 10, 12], [6, 8, 10]]⟩,
  ⟨[(0, 6), (1, 8), (2, 9), (3, 10), (4, 10), (5, 10), (6, 7), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[150089, 281161, 17910345, 139545161, 4, 33, 265, 8777, 273762889],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [14], [], [], [5], [], [], [1], [], [0, 1], [], [], [2], [], [], [], [2, 3], [], [10], [], [10, 12], [], [], [27], [], [], [], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [18, 19], [11], [10, 11, 12, 23, 24], [10, 11, 12, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 7, 8], [2, 3, 8], [10, 12, 24], [26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 23, 24, 25, 26, 27], [22], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 21, 22, 23, 24, 25, 26, 27], [5, 6], [0, 1, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5491


open D5491
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5491
namespace Bench.D5527
namespace D5527
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (0, 20), (1, 2), (1, 20), (2, 3), (2, 12), (2, 20), (3, 4), (3, 12), (3, 16), (4, 5), (4, 16), (4, 17), (5, 6), (5, 17), (6, 7), (6, 13), (6, 17), (7, 8), (7, 13), (8, 9), (8, 13), (8, 15), (9, 10), (9, 15), (9, 19), (10, 11), (10, 19), (11, 18), (11, 19), (12, 13), (12, 14), (12, 16), (12, 18), (12, 20), (13, 14), (13, 15), (13, 16), (13, 17), (14, 15), (14, 18), (14, 19), (15, 19), (16, 17), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [23, 24, 38], [[23, 24, 38]]⟩,
  ⟨[(1, 2)], 1, [22, 26], [[22, 24, 26]]⟩,
  ⟨[], 1, [27, 44], [[26, 27, 44]]⟩,
  ⟨[(1, 3)], 2, [37, 43], [[37, 38, 41], [41, 43, 44]]⟩,
  ⟨[(3, 4)], 1, [32, 33], [[32, 33, 37]]⟩,
  ⟨[(3, 4)], 2, [35, 46], [[42, 43, 46], [33, 35, 42]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 46]]⟩,
  ⟨[(5, 6)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(4, 5)], 2, [3, 36], [[35, 36, 47], [2, 3, 47]]⟩,
  ⟨[(3, 6)], 1, [34, 39], [[32, 34, 39]]⟩,
  ⟨[(6, 7)], 1, [10, 11], [[10, 11, 34]]⟩,
  ⟨[], 1, [9, 13], [[9, 11, 13]]⟩,
  ⟨[(6, 8)], 2, [14, 40], [[13, 14, 45], [39, 40, 45]]⟩,
  ⟨[(3, 8), (7, 9)], 2, [6, 8], [[7, 8, 36], [6, 7, 10]]⟩,
  ⟨[(1, 8), (4, 9)], 2, [25, 28], [[25, 27, 29], [28, 29, 31]]⟩,
  ⟨[(7, 9)], 1, [18, 19], [[18, 19, 40]]⟩,
  ⟨[(0, 10)], 2, [17, 20], [[20, 21, 23], [17, 18, 21]]⟩,
  ⟨[(0, 9), (3, 10)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(4, 9), (5, 10)], 2, [0, 4], [[4, 5, 8], [0, 3, 5]]⟩,
  ⟨[(0, 9), (1, 10), (2, 10), (3, 6), (6, 9), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 299601, 8589934737, 17994321, 2129, 16977, 4, 139629137, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [1], [], [], [0, 1], [], [10], [], [], [13], [], [], [2], [], [], [2, 3], [], [5], [], [4, 5], [], [], [26], [], [], [7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [7, 8], [2, 3, 6, 10, 11, 12, 13, 14, 15], [], [10, 14], [0, 1, 9, 16, 17], [0, 1, 9], [2, 3, 6, 10, 11, 12, 13, 14, 15, 22], [4, 5, 27], [2, 3, 6, 11, 12, 13], [2, 3, 6], [2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 22, 23, 27], [0, 1, 9, 16, 17, 21], [2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 22, 23, 24, 25, 26, 27], [25, 26], [11, 13], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27], [17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5527


open D5527
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5527
namespace Bench.D7023
namespace D7023
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 16), (0, 17), (0, 18), (0, 21), (1, 2), (1, 21), (2, 3), (2, 20), (2, 21), (3, 4), (3, 12), (3, 20), (4, 5), (4, 12), (5, 6), (5, 12), (5, 14), (6, 7), (6, 14), (6, 15), (7, 8), (7, 15), (8, 9), (8, 13), (8, 15), (9, 10), (9, 13), (9, 19), (10, 11), (10, 19), (11, 18), (11, 19), (12, 13), (12, 14), (12, 16), (12, 17), (12, 20), (13, 14), (13, 15), (13, 16), (13, 18), (13, 19), (14, 15), (16, 17), (16, 18), (17, 20), (17, 21), (18, 19), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [0, 5, 7], [[0, 5, 7]]⟩,
  ⟨[], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[], 1, [9, 50], [[9, 10, 50]]⟩,
  ⟨[(1, 3)], 2, [3, 47], [[47, 48, 50], [3, 5, 48]]⟩,
  ⟨[(3, 4)], 1, [2, 45], [[2, 3, 45]]⟩,
  ⟨[(3, 4)], 2, [36, 38], [[36, 37, 45], [37, 38, 47]]⟩,
  ⟨[(1, 4)], 2, [8, 12], [[8, 9, 13], [12, 13, 38]]⟩,
  ⟨[(3, 5)], 1, [4, 46], [[2, 4, 46]]⟩,
  ⟨[(1, 5)], 2, [34, 42], [[41, 42, 46], [34, 36, 41]]⟩,
  ⟨[(5, 6)], 1, [35, 39], [[34, 35, 39]]⟩,
  ⟨[(6, 7)], 1, [17, 18], [[17, 18, 35]]⟩,
  ⟨[], 1, [16, 20], [[16, 18, 20]]⟩,
  ⟨[(6, 8)], 2, [21, 40], [[39, 40, 44], [20, 21, 44]]⟩,
  ⟨[(3, 8), (7, 9)], 2, [11, 14], [[11, 12, 15], [14, 15, 17]]⟩,
  ⟨[(1, 9)], 1, [32], [[1, 4, 32]]⟩,
  ⟨[(5, 8)], 2, [33, 43], [[42, 43, 49], [32, 33, 49]]⟩,
  ⟨[], 1, [28, 29], [[28, 29, 43]]⟩,
  ⟨[(7, 10)], 2, [24, 26], [[25, 26, 40], [24, 25, 28]]⟩,
  ⟨[(7, 9), (8, 10)], 2, [27, 30], [[27, 29, 31], [30, 31, 33]]⟩,
  ⟨[(3, 9), (8, 10)], 2, [19, 22], [[19, 21, 23], [22, 23, 26]]⟩,
  ⟨[(1, 2), (2, 4), (3, 5), (5, 6), (6, 9), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4417, 38357313, 280897, 2181441, 4, 8, 16, 558451009, 577, 32],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [], [29], [], [], [28, 29], [], [], [20], [], [10], [], [10, 11], [], [], [14], [], [], [0], [], [], [0, 1], [], [5], [], [], [2], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3], [0, 1, 4, 10, 11, 12, 13, 14, 15, 16], [10, 11, 15], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [20, 21, 23, 25, 26, 27, 28, 29], [20, 21], [0, 1, 4, 12, 13, 14], [0, 1, 4], [0, 1, 4, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 4, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [5, 6], [13, 14], [24], [19], [25, 26, 27, 28, 29], [26], [0, 1, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7023


open D7023
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7023
namespace Bench.D7239
namespace D7239
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (0, 19), (1, 2), (1, 13), (2, 3), (2, 12), (2, 13), (2, 17), (3, 4), (3, 17), (4, 5), (4, 16), (4, 17), (5, 6), (5, 16), (5, 18), (6, 7), (6, 15), (6, 18), (7, 8), (7, 15), (8, 9), (8, 12), (8, 14), (8, 15), (9, 10), (9, 14), (9, 20), (10, 11), (10, 20), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 19), (14, 19), (14, 20), (15, 18), (16, 17), (16, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 40, 42], [[35, 40, 42]]⟩,
  ⟨[], 1, [43, 47], [[42, 43, 47]]⟩,
  ⟨[(0, 3)], 1, [24, 25], [[24, 25, 35]]⟩,
  ⟨[(2, 3)], 2, [23, 29], [[28, 29, 43], [23, 25, 28]]⟩,
  ⟨[], 1, [27, 31], [[27, 29, 31]]⟩,
  ⟨[(0, 4)], 2, [30, 32], [[32, 33, 47], [30, 31, 33]]⟩,
  ⟨[], 1, [3], [[1, 3, 32]]⟩,
  ⟨[(1, 4)], 2, [2, 34], [[34, 40, 41], [2, 3, 41]]⟩,
  ⟨[(2, 5)], 1, [26, 36], [[24, 26, 36]]⟩,
  ⟨[], 1, [39, 44], [[36, 39, 44]]⟩,
  ⟨[(6, 7)], 1, [37, 46], [[37, 39, 46]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 46]]⟩,
  ⟨[(6, 8)], 2, [15, 19], [[15, 17, 20], [19, 20, 44]]⟩,
  ⟨[(7, 9)], 1, [38, 45], [[37, 38, 45]]⟩,
  ⟨[(2, 10)], 2, [8, 9], [[7, 9, 38], [7, 8, 34]]⟩,
  ⟨[(5, 9), (7, 10)], 2, [18, 21], [[18, 19, 22], [21, 22, 26]]⟩,
  ⟨[(4, 9), (5, 10)], 2, [0, 4], [[4, 5, 8], [0, 2, 5]]⟩,
  ⟨[(2, 9), (6, 10)], 2, [12, 14], [[12, 13, 16], [13, 14, 45]]⟩,
  ⟨[(7, 9)], 2, [6, 10], [[6, 9, 11], [10, 11, 14]]⟩,
  ⟨[(0, 2), (1, 6), (2, 9), (3, 10), (4, 7), (5, 8), (6, 7), (7, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 4, 35951697, 562257, 9297, 529, 136273, 8, 547656785],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [5], [], [], [4, 5], [], [], [0], [], [], [0, 1], [], [2], [], [], [], [11], [], [6], [], [0, 1, 2, 3, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16], [], [6, 7], [], [24], [], [], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27], [21, 22], [4, 5, 9], [0, 1, 2, 3, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 25], [0, 1, 2, 3, 8, 10, 11, 12, 13, 14, 15], [0, 1, 3, 8, 10], [8], [0, 1, 2, 3, 8, 10, 13, 14], [4, 5, 9, 17, 18], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 25, 27], [23, 24], [11, 12], [0, 1, 3], [2, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7239


open D7239
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7239
namespace Bench.D7244
namespace D7244
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (0, 15), (0, 21), (1, 2), (1, 15), (2, 3), (2, 14), (2, 15), (3, 4), (3, 13), (3, 14), (3, 17), (4, 5), (4, 17), (5, 6), (5, 17), (5, 20), (6, 7), (6, 20), (7, 8), (7, 12), (7, 18), (7, 20), (8, 9), (8, 18), (8, 19), (9, 10), (9, 19), (10, 11), (10, 16), (10, 19), (10, 21), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 18), (12, 20), (12, 21), (13, 14), (13, 17), (13, 20), (14, 15), (16, 18), (16, 19), (16, 21), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [31, 32, 47], [[31, 32, 47]]⟩,
  ⟨[(0, 2)], 1, [33, 48], [[31, 33, 48]]⟩,
  ⟨[], 1, [38, 41], [[38, 41, 48]]⟩,
  ⟨[(0, 4)], 2, [39, 50], [[38, 39, 46], [46, 47, 50]]⟩,
  ⟨[(0, 4)], 1, [2, 4], [[2, 4, 41]]⟩,
  ⟨[], 1, [34], [[1, 4, 34]]⟩,
  ⟨[(2, 4)], 2, [30], [[30, 33, 34]]⟩,
  ⟨[(0, 4)], 1, [26, 27], [[26, 27, 50]]⟩,
  ⟨[(3, 5)], 2, [21, 22], [[21, 23, 26], [22, 23, 39]]⟩,
  ⟨[(2, 5)], 1, [3, 37], [[2, 3, 37]]⟩,
  ⟨[], 1, [36, 45], [[36, 37, 45]]⟩,
  ⟨[(6, 7)], 1, [35, 42], [[35, 36, 42]]⟩,
  ⟨[(2, 8)], 2, [24, 44], [[35, 40, 44], [22, 24, 40]]⟩,
  ⟨[(2, 8)], 1, [11, 12], [[11, 12, 42]]⟩,
  ⟨[(6, 8)], 2, [7, 9], [[7, 8, 12], [8, 9, 45]]⟩,
  ⟨[(2, 8), (6, 9)], 2, [13, 49], [[11, 13, 43], [43, 44, 49]]⟩,
  ⟨[(1, 8), (3, 9)], 2, [25, 28], [[25, 27, 29], [28, 29, 32]]⟩,
  ⟨[(5, 8), (6, 9)], 2, [0, 5], [[5, 6, 9], [0, 3, 6]]⟩,
  ⟨[(3, 9)], 1, [17, 18], [[17, 18, 49]]⟩,
  ⟨[(1, 10)], 2, [10, 14], [[10, 13, 15], [14, 15, 17]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [16, 19], [[16, 18, 20], [19, 20, 24]]⟩,
  ⟨[(0, 8), (1, 3), (4, 7), (5, 9), (6, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 2209, 289, 8, 2452178081, 8353, 8996001, 136922273, 279713, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [6], [], [], [5, 6], [], [], [11], [], [], [2], [], [2, 3], [], [], [0], [], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [], [0, 1], [], [19], [], [], [7], [], [], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29], [5, 6, 11, 12, 13, 16, 17, 18], [5, 6, 12, 17, 18], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 29], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20], [2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 16, 17, 18], [24], [11, 13], [9], [2, 3, 4, 9, 10], [5, 6, 12], [7, 8, 19, 21, 26, 29], [7, 8, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 29], [2, 3, 4], [19, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7244


open D7244
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7244
namespace Bench.D7248
namespace D7248
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (0, 15), (0, 21), (1, 2), (1, 15), (2, 3), (2, 14), (2, 15), (3, 4), (3, 13), (3, 14), (3, 17), (4, 5), (4, 17), (5, 6), (5, 17), (5, 20), (6, 7), (6, 20), (7, 8), (7, 12), (7, 18), (7, 20), (8, 9), (8, 18), (9, 10), (9, 16), (9, 18), (9, 19), (10, 11), (10, 19), (11, 19), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 18), (12, 20), (12, 21), (13, 14), (13, 17), (13, 20), (14, 15), (16, 18), (16, 19), (16, 21), (17, 20), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 34], [[1, 4, 34]]⟩,
  ⟨[(0, 1)], 1, [2, 41], [[2, 4, 41]]⟩,
  ⟨[], 1, [38, 48], [[38, 41, 48]]⟩,
  ⟨[(0, 2)], 2, [33, 47], [[47, 48, 50], [33, 34, 50]]⟩,
  ⟨[], 1, [28, 30], [[28, 30, 47]]⟩,
  ⟨[(0, 4)], 2, [29, 39], [[38, 39, 46], [28, 29, 46]]⟩,
  ⟨[(1, 4)], 1, [3, 37], [[2, 3, 37]]⟩,
  ⟨[], 1, [36, 45], [[36, 37, 45]]⟩,
  ⟨[], 1, [8, 9], [[8, 9, 45]]⟩,
  ⟨[(4, 6)], 2, [0, 5], [[0, 3, 6], [5, 6, 9]]⟩,
  ⟨[(5, 7)], 1, [35, 42], [[35, 36, 42]]⟩,
  ⟨[(4, 7)], 2, [7, 11], [[7, 8, 12], [11, 12, 42]]⟩,
  ⟨[(0, 7), (2, 8)], 2, [27, 31], [[31, 32, 33], [27, 30, 32]]⟩,
  ⟨[(1, 8)], 1, [22, 23], [[22, 23, 39]]⟩,
  ⟨[(4, 9)], 2, [24, 44], [[35, 40, 44], [22, 24, 40]]⟩,
  ⟨[(3, 8), (4, 9)], 2, [21, 25], [[21, 23, 26], [25, 26, 29]]⟩,
  ⟨[(2, 8), (4, 9)], 2, [13, 49], [[11, 13, 43], [43, 44, 49]]⟩,
  ⟨[(8, 9)], 1, [10, 15], [[10, 13, 15]]⟩,
  ⟨[(8, 9)], 2, [14, 18], [[14, 15, 17], [17, 18, 49]]⟩,
  ⟨[(3, 9)], 2, [16, 19], [[16, 18, 20], [19, 20, 24]]⟩,
  ⟨[(0, 6), (1, 5), (2, 6), (3, 8), (4, 8), (5, 9), (6, 10), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 2209, 289, 8, 304694433, 8353, 8996001, 1110000801, 279713, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [17], [], [], [17, 18], [], [], [14], [], [], [4], [], [2, 4], [], [], [0], [], [0, 1, 2, 3, 4, 5, 6, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21], [], [0, 1], [], [7], [], [], [7, 8], [], [], [13], [12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [14, 15, 16, 17, 18, 19, 20, 21], [17, 18, 19, 20, 21], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21], [2, 3, 4, 5, 6, 9, 14, 15, 16, 17, 18, 19, 20, 21], [28], [14, 15], [5], [2, 3, 4, 5, 6], [17, 18, 19], [7, 8, 23], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7248


open D7248
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7248
namespace Bench.D7250
namespace D7250
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 16), (0, 19), (1, 2), (1, 16), (2, 3), (2, 13), (2, 16), (3, 4), (3, 13), (3, 14), (4, 5), (4, 14), (4, 18), (5, 6), (5, 18), (6, 7), (6, 12), (6, 18), (7, 8), (7, 12), (7, 15), (8, 9), (8, 15), (8, 20), (9, 10), (9, 20), (10, 11), (10, 17), (10, 20), (11, 17), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (13, 16), (14, 18), (15, 17), (15, 20), (16, 19), (17, 19), (17, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [9, 11, 13], [[9, 11, 13]]⟩,
  ⟨[], 1, [14, 42], [[13, 14, 42]]⟩,
  ⟨[], 1, [34, 38], [[34, 38, 42]]⟩,
  ⟨[(1, 4)], 2, [10, 33], [[10, 11, 40], [33, 34, 40]]⟩,
  ⟨[], 1, [36, 41], [[33, 36, 41]]⟩,
  ⟨[(4, 5)], 1, [39, 45], [[36, 39, 45]]⟩,
  ⟨[], 1, [2, 3], [[2, 3, 45]]⟩,
  ⟨[], 1, [32], [[1, 3, 32]]⟩,
  ⟨[(5, 6)], 2, [31, 37], [[31, 32, 46], [37, 39, 46]]⟩,
  ⟨[(3, 6), (4, 7)], 2, [6, 8], [[6, 7, 10], [7, 8, 41]]⟩,
  ⟨[(4, 7)], 1, [35, 43], [[35, 37, 43]]⟩,
  ⟨[], 1, [44, 47], [[43, 44, 47]]⟩,
  ⟨[(3, 8)], 2, [28, 30], [[29, 30, 47], [28, 29, 31]]⟩,
  ⟨[(4, 8), (5, 9)], 2, [0, 4], [[4, 5, 8], [0, 2, 5]]⟩,
  ⟨[(3, 9)], 1, [24, 25], [[24, 25, 44]]⟩,
  ⟨[(7, 10)], 2, [20, 21], [[20, 22, 24], [21, 22, 35]]⟩,
  ⟨[(5, 9), (7, 10)], 2, [23, 26], [[26, 27, 30], [23, 25, 27]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [17, 19], [[18, 19, 38], [17, 18, 21]]⟩,
  ⟨[(2, 9)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(0, 8), (1, 3), (2, 6), (3, 8), (4, 9), (5, 10), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[299601, 145, 2129, 4362833, 4, 613585489, 16977, 8, 34771537],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [10], [], [], [9, 10], [], [15], [], [], [27], [], [], [0], [], [], [0, 1], [], [3], [], [], [6], [], [], [5], [], [], [4, 5], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 15, 23, 24, 25, 26, 27], [0, 1, 2, 25, 26, 27], [3, 7], [0, 1, 2, 9, 10, 15, 16, 22, 23, 24, 25, 26, 27], [3, 4, 5, 6, 7, 8, 11, 13, 14], [0, 1, 2], [0, 1, 2, 9, 10, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27], [15, 23], [9, 10, 16], [26, 27], [4, 5, 6, 8, 11, 13], [6, 8], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27], [4, 5, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7250


open D7250
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7250
namespace Bench.D7251
namespace D7251
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 14), (0, 16), (1, 2), (1, 14), (2, 3), (2, 14), (2, 15), (3, 4), (3, 15), (3, 18), (4, 5), (4, 18), (5, 6), (5, 13), (5, 18), (6, 7), (6, 13), (6, 19), (7, 8), (7, 19), (7, 20), (8, 9), (8, 20), (9, 10), (9, 17), (9, 20), (10, 11), (10, 16), (10, 17), (11, 16), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (12, 20), (13, 18), (13, 19), (14, 15), (15, 18), (16, 17), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 32], [[1, 4, 32]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 32]]⟩,
  ⟨[(0, 2)], 1, [2, 36], [[2, 4, 36]]⟩,
  ⟨[(0, 2)], 2, [31, 37], [[36, 37, 45], [30, 31, 45]]⟩,
  ⟨[(2, 3)], 1, [26, 27], [[26, 27, 31]]⟩,
  ⟨[(2, 3)], 2, [28, 40], [[37, 40, 46], [27, 28, 46]]⟩,
  ⟨[(3, 4)], 1, [24, 25], [[24, 25, 28]]⟩,
  ⟨[(3, 5)], 1, [39, 47], [[39, 40, 47]]⟩,
  ⟨[(3, 5)], 2, [21, 22], [[21, 23, 25], [22, 23, 47]]⟩,
  ⟨[(3, 6)], 1, [33, 42], [[33, 39, 42]]⟩,
  ⟨[], 1, [19, 20], [[19, 20, 42]]⟩,
  ⟨[(6, 8)], 1, [38, 41], [[33, 38, 41]]⟩,
  ⟨[(7, 8)], 2, [15, 17], [[16, 17, 41], [15, 16, 19]]⟩,
  ⟨[(3, 8), (6, 9)], 2, [18], [[18, 20, 22]]⟩,
  ⟨[(0, 8)], 1, [3, 34], [[2, 3, 34]]⟩,
  ⟨[(7, 8)], 2, [43, 44], [[35, 38, 44], [34, 35, 43]]⟩,
  ⟨[(6, 9)], 1, [13, 14], [[13, 14, 17]]⟩,
  ⟨[(6, 9)], 2, [10, 11], [[10, 12, 14], [11, 12, 44]]⟩,
  ⟨[(8, 9)], 2, [7, 8], [[8, 9, 43], [7, 9, 11]]⟩,
  ⟨[(7, 9)], 2, [0, 5], [[0, 3, 6], [5, 6, 8]]⟩,
  ⟨[(0, 9), (1, 10), (2, 7), (3, 8), (4, 6), (5, 8), (6, 9), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 74913, 8, 545, 16, 153396385, 4257, 1090721, 8692897],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [0], [], [0, 1], [], [], [3], [], [], [4], [], [], [4, 6], [], [12], [], [], [10], [], [], [16], [], [], [16, 19], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13], [9], [0, 1, 2, 8, 9], [25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [0, 1, 2, 3, 5, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18], [4, 6, 11], [12, 14], [0, 1, 2], [3, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25], [16, 19, 21], [10, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7251


open D7251
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7251
noncomputable def D5491seed1_0 := weave 18 Bench.D5491.init Bench.D5527.init
noncomputable def D5491seed1_1 := weave 18 Bench.D7023.init Bench.D7239.init
noncomputable def D5491seed1_2 := weave 18 Bench.D7244.init Bench.D7248.init
noncomputable def D5491seed1_3 := weave 18 Bench.D7250.init Bench.D7251.init
noncomputable def D5491seed2_0 := weave 19 D5491seed1_0 D5491seed1_1
noncomputable def D5491seed2_1 := weave 19 D5491seed1_2 D5491seed1_3
noncomputable def D5491seed3_0 := weave 20 D5491seed2_0 D5491seed2_1
theorem D5491v0 : Verified Wide12x3.dims Wide12x3.wires D5491seed3_0 0 D5491seed3_0 := start _ _ _
theorem D5491ck8 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 8 D5491seed3_0 = true := by decide +kernel
theorem D5491v8 : Verified Wide12x3.dims Wide12x3.wires D5491seed3_0 8 (validMask Wide12x3.dims) := chunk_verified (n:=8) Wide12x3.good Wide12x3.perm D5491v0 D5491ck8
theorem D5491split3_0 : Full Wide12x2.dims Wide12x2.wires D5491seed2_0 8 ∧ Full Wide12x2.dims Wide12x2.wires D5491seed2_1 8 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D5491v8
theorem D5491split2_0 : Full Wide12x1.dims Wide12x1.wires D5491seed1_0 8 ∧ Full Wide12x1.dims Wide12x1.wires D5491seed1_1 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D5491split3_0.1
theorem D5491split2_1 : Full Wide12x1.dims Wide12x1.wires D5491seed1_2 8 ∧ Full Wide12x1.dims Wide12x1.wires D5491seed1_3 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D5491split3_0.2
theorem D5491split1_0 : Full gs net Bench.D5491.init 8 ∧ Full gs net Bench.D5527.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5491split2_0.1
theorem D5491split1_1 : Full gs net Bench.D7023.init 8 ∧ Full gs net Bench.D7239.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5491split2_0.2
theorem D5491split1_2 : Full gs net Bench.D7244.init 8 ∧ Full gs net Bench.D7248.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5491split2_1.1
theorem D5491split1_3 : Full gs net Bench.D7250.init 8 ∧ Full gs net Bench.D7251.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5491split2_1.2
theorem Bench.D5491.result : Certified Bench.D5491.D5491.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5491.program_ok routing D5491split1_0.1
#print axioms Bench.D5491.result
theorem Bench.D5527.result : Certified Bench.D5527.D5527.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5527.program_ok routing D5491split1_0.2
#print axioms Bench.D5527.result
theorem Bench.D7023.result : Certified Bench.D7023.D7023.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7023.program_ok routing D5491split1_1.1
#print axioms Bench.D7023.result
theorem Bench.D7239.result : Certified Bench.D7239.D7239.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7239.program_ok routing D5491split1_1.2
#print axioms Bench.D7239.result
theorem Bench.D7244.result : Certified Bench.D7244.D7244.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7244.program_ok routing D5491split1_2.1
#print axioms Bench.D7244.result
theorem Bench.D7248.result : Certified Bench.D7248.D7248.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7248.program_ok routing D5491split1_2.2
#print axioms Bench.D7248.result
theorem Bench.D7250.result : Certified Bench.D7250.D7250.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7250.program_ok routing D5491split1_3.1
#print axioms Bench.D7250.result
theorem Bench.D7251.result : Certified Bench.D7251.D7251.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7251.program_ok routing D5491split1_3.2
#print axioms Bench.D7251.result
