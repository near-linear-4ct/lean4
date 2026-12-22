import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D1674
namespace D1674
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 19), (1, 21), (2, 3), (2, 20), (2, 21), (3, 4), (3, 18), (3, 20), (4, 5), (4, 18), (5, 6), (5, 12), (5, 13), (5, 18), (6, 7), (6, 12), (7, 8), (7, 12), (7, 14), (7, 15), (8, 9), (8, 14), (9, 10), (9, 14), (9, 16), (10, 11), (10, 16), (11, 13), (11, 16), (11, 19), (12, 13), (12, 15), (13, 15), (13, 16), (13, 17), (13, 18), (13, 19), (14, 15), (14, 16), (15, 16), (17, 18), (17, 19), (17, 20), (17, 21), (18, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [6, 7, 11], [[6, 7, 11]]⟩,
  ⟨[(1, 2)], 1, [8, 50], [[7, 8, 50]]⟩,
  ⟨[], 1, [46, 47], [[46, 47, 50]]⟩,
  ⟨[(1, 4)], 2, [10, 44], [[44, 46, 48], [10, 11, 48]]⟩,
  ⟨[(2, 4)], 1, [3, 5], [[3, 5, 8]]⟩,
  ⟨[(1, 4)], 2, [4, 45], [[4, 5, 49], [45, 47, 49]]⟩,
  ⟨[(2, 4)], 2, [39, 40], [[38, 40, 45], [38, 39, 44]]⟩,
  ⟨[(4, 5)], 1, [16, 17], [[16, 17, 39]]⟩,
  ⟨[(3, 5)], 2, [9, 12], [[12, 13, 17], [9, 10, 13]]⟩,
  ⟨[(4, 6)], 1, [31, 33], [[31, 33, 40]]⟩,
  ⟨[], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(2, 6)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(2, 6)], 1, [32, 37], [[31, 32, 37]]⟩,
  ⟨[], 1, [36, 43], [[36, 37, 43]]⟩,
  ⟨[(3, 8)], 2, [15, 35], [[15, 16, 34], [34, 35, 36]]⟩,
  ⟨[(3, 8)], 1, [41, 42], [[41, 42, 43]]⟩,
  ⟨[(3, 9)], 2, [21, 22], [[22, 23, 41], [21, 23, 35]]⟩,
  ⟨[(6, 9)], 1, [29, 30], [[29, 30, 32]]⟩,
  ⟨[(3, 9)], 2, [26, 27], [[26, 28, 30], [27, 28, 42]]⟩,
  ⟨[(6, 9)], 2, [20, 24], [[24, 25, 27], [20, 22, 25]]⟩,
  ⟨[(7, 9), (8, 10)], 2, [14, 18], [[14, 15, 19], [18, 19, 21]]⟩,
  ⟨[(0, 2), (3, 5), (5, 9), (6, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37449, 70217, 4477513, 8671817, 286544457, 274877977161, 1097, 4, 137, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [14], [], [], [], [24], [], [], [29], [], [18], [], [], [], [17, 18], [], [0], [], [0, 1], [], [], [], [3], [], [2, 3], [], [], [4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [4, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [10], [0, 1, 8], [0, 1, 8, 10, 11], [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12], [], [17, 18, 19], [14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [7], [2, 3, 5], [2, 3, 5, 7, 9], [17, 18, 19, 21], [14, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29], [17, 18, 19, 21, 25, 26, 29], [17, 18, 19, 21, 24, 25, 26, 27, 28, 29], [26, 29], [14, 22], [24, 28]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1674


open D1674
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1674
namespace Bench.D1677
namespace D1677
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 20), (1, 21), (2, 3), (2, 20), (3, 4), (3, 15), (3, 18), (3, 20), (4, 5), (4, 13), (4, 18), (5, 6), (5, 13), (5, 19), (6, 7), (6, 19), (7, 8), (7, 16), (7, 17), (7, 19), (8, 9), (8, 17), (9, 10), (9, 12), (9, 17), (10, 11), (10, 12), (11, 12), (11, 14), (11, 21), (12, 14), (12, 17), (13, 16), (13, 18), (13, 19), (14, 15), (14, 17), (14, 20), (14, 21), (15, 17), (15, 18), (15, 20), (16, 17), (16, 18), (16, 19), (17, 18), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [21, 22, 46], [[21, 22, 46]]⟩,
  ⟨[(0, 2)], 1, [23, 48], [[21, 23, 48]]⟩,
  ⟨[], 1, [36, 38], [[36, 38, 48]]⟩,
  ⟨[(0, 4)], 2, [37, 49], [[46, 47, 49], [36, 37, 47]]⟩,
  ⟨[(2, 4)], 1, [18, 19], [[18, 19, 23]]⟩,
  ⟨[(0, 4)], 2, [15, 16], [[15, 17, 19], [16, 17, 38]]⟩,
  ⟨[(3, 4)], 2, [12, 14], [[12, 13, 16], [13, 14, 37]]⟩,
  ⟨[(2, 5)], 1, [43, 44], [[43, 44, 49]]⟩,
  ⟨[(2, 5)], 2, [8, 9], [[9, 10, 44], [8, 10, 14]]⟩,
  ⟨[(2, 6)], 1, [39, 40], [[39, 40, 43]]⟩,
  ⟨[(2, 7)], 2, [11, 41], [[9, 11, 45], [39, 41, 45]]⟩,
  ⟨[(6, 7)], 1, [6, 7], [[6, 7, 11]]⟩,
  ⟨[], 1, [3, 4], [[3, 4, 7]]⟩,
  ⟨[(6, 8)], 2, [5, 42], [[41, 42, 50], [4, 5, 50]]⟩,
  ⟨[(8, 9)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [33], [[1, 2, 33]]⟩,
  ⟨[(8, 9)], 2, [32], [[32, 33, 42]]⟩,
  ⟨[(2, 8)], 2, [31, 35], [[31, 32, 34], [34, 35, 40]]⟩,
  ⟨[(1, 9)], 1, [20, 25], [[20, 22, 25]]⟩,
  ⟨[(1, 9)], 2, [24, 27], [[27, 28, 35], [24, 25, 28]]⟩,
  ⟨[(8, 9)], 2, [26, 29], [[26, 27, 30], [29, 30, 31]]⟩,
  ⟨[(0, 2), (1, 6), (2, 7), (3, 5), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[152342857, 8521, 4917072201, 585, 2396489, 4493641, 1097, 135497, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [9], [], [12], [], [], [], [12, 13], [], [], [18], [], [20], [], [], [22], [], [], [], [22, 24], [], [4], [], [], [3, 4], [], [0], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 5], [2, 3, 4], [20, 22, 23, 24, 27, 28], [18, 21], [20, 23], [0, 1, 2, 3, 4, 5, 6, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [17], [12, 13, 14], [29], [18, 20, 21, 22, 23, 24, 26, 27, 28], [22, 24, 28], [18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [9, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1677


open D1677
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1677
namespace Bench.D1693
namespace D1693
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 18), (3, 4), (3, 17), (3, 18), (3, 19), (4, 5), (4, 13), (4, 17), (5, 6), (5, 12), (5, 13), (6, 7), (6, 12), (7, 8), (7, 12), (7, 16), (8, 9), (8, 16), (9, 10), (9, 15), (9, 16), (10, 11), (10, 15), (11, 15), (11, 20), (12, 13), (12, 14), (12, 16), (13, 14), (13, 17), (14, 15), (14, 16), (14, 17), (15, 16), (15, 17), (15, 19), (15, 20), (17, 19), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [13, 14, 36], [[13, 14, 36]]⟩,
  ⟨[], 1, [35, 39], [[35, 36, 39]]⟩,
  ⟨[(1, 3)], 1, [8, 9], [[8, 9, 14]]⟩,
  ⟨[(1, 4)], 1, [37, 41], [[37, 39, 41]]⟩,
  ⟨[(1, 4)], 2, [11, 42], [[41, 42, 44], [9, 11, 44]]⟩,
  ⟨[(4, 5)], 1, [10, 45], [[10, 11, 45]]⟩,
  ⟨[(4, 5)], 2, [43, 46], [[45, 46, 47], [42, 43, 47]]⟩,
  ⟨[(5, 6)], 1, [30, 31], [[30, 31, 43]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(5, 6)], 2, [0, 4], [[4, 5, 46], [0, 2, 5]]⟩,
  ⟨[(2, 7)], 1, [32, 33], [[32, 33, 35]]⟩,
  ⟨[(1, 7)], 2, [34, 40], [[33, 34, 38], [37, 38, 40]]⟩,
  ⟨[(2, 7), (4, 8)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(0, 7), (1, 8)], 2, [12, 16], [[16, 17, 32], [12, 13, 17]]⟩,
  ⟨[], 1, [15, 19], [[15, 16, 19]]⟩,
  ⟨[(2, 8)], 2, [18, 22], [[18, 19, 21], [21, 22, 34]]⟩,
  ⟨[(4, 9)], 1, [26, 27], [[26, 27, 40]]⟩,
  ⟨[(5, 10)], 2, [25, 28], [[25, 26, 29], [28, 29, 30]]⟩,
  ⟨[(4, 9), (5, 10)], 2, [20, 23], [[20, 22, 24], [23, 24, 27]]⟩,
  ⟨[(0, 6), (1, 6), (2, 6), (4, 7), (5, 6), (6, 8), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[69961, 8521, 8590004553, 76845385, 4493641, 585, 17, 2121, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [16], [], [11], [], [], [10, 11], [], [], [], [25], [], [], [9], [], [7], [], [5, 7], [], [], [0], [], [], [0, 1], [], [2], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [8, 9], [], [5, 6, 7], [8, 9, 14], [25, 27], [0, 1, 4, 5, 6, 7, 12, 13], [5, 6, 7, 12], [8, 9, 14, 25, 26, 27], [0, 1, 4], [0, 1, 4, 5, 6, 7, 8, 9, 12, 13, 14, 24, 25, 26, 27], [0, 1, 4, 5, 6, 7, 8, 9, 12, 13, 14, 22, 23, 24, 25, 26, 27], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27], [23], [10, 11, 21], [15, 16], [10, 11, 15, 16, 19, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1693


open D1693
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1693
namespace Bench.D1695
namespace D1695
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 13), (1, 20), (2, 3), (2, 13), (2, 17), (3, 4), (3, 15), (3, 17), (4, 5), (4, 15), (4, 16), (5, 6), (5, 16), (5, 18), (6, 7), (6, 18), (7, 8), (7, 18), (7, 19), (8, 9), (8, 19), (9, 10), (9, 12), (9, 19), (10, 11), (10, 12), (11, 12), (11, 20), (12, 13), (12, 14), (12, 17), (12, 19), (12, 20), (13, 17), (13, 20), (14, 15), (14, 16), (14, 17), (14, 18), (14, 19), (15, 16), (15, 17), (16, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 38], [[4, 5, 38]]⟩,
  ⟨[(0, 2)], 2, [30, 32], [[32, 36, 38], [30, 31, 36]]⟩,
  ⟨[], 1, [34, 37], [[32, 34, 37]]⟩,
  ⟨[(0, 3)], 2, [3, 8], [[7, 8, 37], [3, 4, 7]]⟩,
  ⟨[], 1, [6, 11], [[6, 8, 11]]⟩,
  ⟨[], 1, [10, 45], [[10, 11, 45]]⟩,
  ⟨[], 1, [39, 41], [[39, 41, 45]]⟩,
  ⟨[(5, 7)], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[(6, 7)], 2, [14, 40], [[13, 14, 44], [39, 40, 44]]⟩,
  ⟨[(0, 7), (5, 8)], 2, [33], [[33, 34, 41]]⟩,
  ⟨[(5, 7)], 1, [42, 46], [[40, 42, 46]]⟩,
  ⟨[(5, 8)], 2, [35, 47], [[33, 35, 43], [42, 43, 47]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 47]]⟩,
  ⟨[(7, 9)], 1, [26, 27], [[26, 27, 35]]⟩,
  ⟨[(7, 9)], 2, [20, 23], [[20, 22, 24], [23, 24, 27]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [12, 17], [[12, 14, 16], [16, 17, 46]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [25, 28], [[28, 29, 30], [25, 26, 29]]⟩,
  ⟨[(7, 9), (8, 10)], 2, [15, 18], [[15, 17, 19], [18, 19, 21]]⟩,
  ⟨[(0, 1), (1, 3), (2, 4), (3, 6), (5, 9), (6, 10), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[76845641, 17, 8666780233, 1097, 16969, 265, 135753, 4493897, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [26], [], [21], [], [], [], [19], [], [16], [], [], [4], [], [], [0], [], [0, 1], [], [], [6], [], [], [6, 7], [], [3], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [6, 7, 8], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26], [20, 21], [25, 26], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19], [0, 1, 6, 7, 8, 9, 10, 11], [6, 7, 8, 10], [14, 16], [18, 19], [4, 5], [0, 1, 9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1695


open D1695
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1695
namespace Bench.D1696
namespace D1696
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 17), (1, 20), (2, 3), (2, 16), (2, 17), (3, 4), (3, 15), (3, 16), (4, 5), (4, 15), (5, 6), (5, 15), (5, 18), (6, 7), (6, 12), (6, 18), (7, 8), (7, 12), (7, 19), (8, 9), (8, 19), (9, 10), (9, 14), (9, 19), (10, 11), (10, 14), (11, 14), (11, 20), (12, 13), (12, 18), (12, 19), (13, 14), (13, 15), (13, 16), (13, 18), (13, 19), (14, 16), (14, 17), (14, 19), (14, 20), (15, 16), (15, 18), (16, 17), (17, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 37, 44], [[36, 37, 44]]⟩,
  ⟨[(0, 2)], 1, [38, 45], [[36, 38, 45]]⟩,
  ⟨[(2, 3)], 1, [32, 33], [[32, 33, 38]]⟩,
  ⟨[(3, 4)], 1, [34, 39], [[32, 34, 39]]⟩,
  ⟨[(1, 4)], 2, [40, 42], [[35, 39, 42], [35, 37, 40]]⟩,
  ⟨[(2, 5)], 1, [15, 16], [[15, 16, 45]]⟩,
  ⟨[(3, 5)], 2, [14, 18], [[18, 19, 33], [14, 16, 19]]⟩,
  ⟨[(4, 6)], 1, [41, 46], [[40, 41, 46]]⟩,
  ⟨[(0, 7)], 1, [10, 11], [[10, 11, 44]]⟩,
  ⟨[(0, 7)], 2, [6, 8], [[6, 7, 11], [7, 8, 46]]⟩,
  ⟨[(6, 8)], 1, [43, 47], [[41, 43, 47]]⟩,
  ⟨[(6, 8)], 2, [3, 5], [[4, 5, 47], [3, 4, 8]]⟩,
  ⟨[(6, 9)], 1, [30, 31], [[30, 31, 43]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(6, 9)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(1, 8), (4, 9)], 2, [17, 22], [[21, 22, 34], [17, 18, 21]]⟩,
  ⟨[(0, 8), (3, 9)], 2, [9, 12], [[9, 10, 13], [12, 13, 15]]⟩,
  ⟨[(2, 9)], 1, [26, 27], [[26, 27, 42]]⟩,
  ⟨[(6, 10)], 2, [25, 28], [[25, 26, 29], [28, 29, 30]]⟩,
  ⟨[(3, 9), (6, 10)], 2, [20, 23], [[20, 22, 24], [23, 24, 27]]⟩,
  ⟨[(0, 4), (2, 7), (3, 8), (4, 7), (6, 7), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[283209, 4295250505, 76698185, 1097, 137, 17, 70217, 4346441, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [9], [], [], [13], [], [], [15], [], [5], [], [5, 6], [], [], [], [20], [], [8], [], [], [0], [], [], [0, 1], [], [2], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [19, 20], [7, 8], [0, 1, 4, 7, 8, 22, 24], [5, 6, 19, 20, 21, 25, 26], [5, 6, 15, 17, 19, 20, 21, 25, 26, 27], [19, 20, 25], [7, 8, 24], [0, 1, 4, 5, 6, 7, 8, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 4, 5, 6, 7, 8, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 4], [0, 1, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [15, 17], [5, 6, 21], [13, 16], [9, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1696


open D1696
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1696
namespace Bench.D1697
namespace D1697
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 17), (1, 20), (2, 3), (2, 14), (2, 20), (3, 4), (3, 13), (3, 14), (4, 5), (4, 13), (5, 6), (5, 13), (5, 19), (6, 7), (6, 19), (7, 8), (7, 18), (7, 19), (8, 9), (8, 12), (8, 18), (9, 10), (9, 12), (9, 16), (10, 11), (10, 16), (11, 16), (11, 17), (12, 13), (12, 15), (12, 16), (12, 18), (13, 14), (13, 15), (13, 18), (13, 19), (14, 15), (14, 20), (15, 16), (15, 17), (15, 20), (16, 17), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 5, 8], [[3, 5, 8]]⟩,
  ⟨[], 1, [7, 41], [[7, 8, 41]]⟩,
  ⟨[], 1, [40, 44], [[40, 41, 44]]⟩,
  ⟨[(1, 3)], 2, [4, 43], [[43, 44, 46], [4, 5, 46]]⟩,
  ⟨[], 1, [42, 45], [[42, 43, 45]]⟩,
  ⟨[(4, 5)], 1, [33, 34], [[33, 34, 42]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 34]]⟩,
  ⟨[(4, 7)], 1, [30, 31], [[30, 31, 45]]⟩,
  ⟨[(4, 8)], 2, [25, 28], [[28, 29, 30], [25, 27, 29]]⟩,
  ⟨[(2, 8)], 1, [6, 11], [[6, 7, 11]]⟩,
  ⟨[(1, 8)], 2, [10, 37], [[10, 11, 36], [36, 37, 40]]⟩,
  ⟨[(4, 9)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(3, 8)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(4, 7), (5, 8)], 2, [32], [[32, 33, 37]]⟩,
  ⟨[(6, 7)], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[(6, 7)], 2, [24, 38], [[23, 24, 35], [32, 35, 38]]⟩,
  ⟨[], 1, [39, 47], [[38, 39, 47]]⟩,
  ⟨[(7, 8)], 2, [19, 21], [[19, 20, 24], [20, 21, 47]]⟩,
  ⟨[(7, 9)], 1, [15, 16], [[15, 16, 39]]⟩,
  ⟨[(7, 9)], 2, [14, 17], [[14, 16, 18], [17, 18, 21]]⟩,
  ⟨[(3, 9), (7, 10)], 2, [9, 12], [[12, 13, 15], [9, 10, 13]]⟩,
  ⟨[(0, 5), (1, 5), (2, 5), (3, 9), (4, 10), (5, 9), (6, 7), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9065033, 1097, 137, 8598999625, 139088457, 4, 1200713, 70217, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [12], [], [], [], [27], [], [], [16], [], [1], [], [0, 1], [], [], [2], [], [], [2, 3], [], [], [5], [], [10], [], [], [18], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [], [10, 20], [5, 8], [14, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11], [0, 1, 2, 3, 4, 6, 7], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 16], [26, 27], [10, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 16, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27], [12, 24], [2, 3, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1697


open D1697
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1697
namespace Bench.D1698
namespace D1698
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 17), (2, 19), (3, 4), (3, 17), (4, 5), (4, 13), (4, 17), (4, 18), (5, 6), (5, 13), (6, 7), (6, 13), (6, 16), (7, 8), (7, 16), (8, 9), (8, 12), (8, 16), (9, 10), (9, 12), (10, 11), (10, 12), (10, 15), (11, 15), (11, 20), (12, 14), (12, 15), (12, 16), (13, 14), (13, 16), (13, 18), (14, 15), (14, 16), (14, 18), (15, 17), (15, 18), (15, 19), (15, 20), (17, 18), (17, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [6, 7, 10], [[6, 7, 10]]⟩,
  ⟨[(1, 2)], 1, [8, 46], [[7, 8, 46]]⟩,
  ⟨[(1, 3)], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[], 1, [14, 45], [[13, 14, 45]]⟩,
  ⟨[(1, 4)], 2, [42, 43], [[41, 43, 46], [41, 42, 45]]⟩,
  ⟨[(2, 5)], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[(2, 5)], 2, [5, 44], [[4, 5, 47], [43, 44, 47]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 44]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(5, 6)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(1, 6)], 1, [12, 37], [[12, 14, 37]]⟩,
  ⟨[(4, 6)], 2, [35, 38], [[35, 37, 40], [38, 40, 42]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 38]]⟩,
  ⟨[(6, 8)], 2, [34, 36], [[32, 34, 39], [35, 36, 39]]⟩,
  ⟨[(5, 7), (6, 8)], 2, [27, 28], [[28, 29, 33], [27, 29, 30]]⟩,
  ⟨[(6, 8)], 1, [18, 19], [[18, 19, 36]]⟩,
  ⟨[(4, 9)], 2, [11, 15], [[15, 16, 18], [11, 12, 16]]⟩,
  ⟨[(5, 9)], 1, [23, 24], [[23, 24, 34]]⟩,
  ⟨[(4, 9)], 2, [17, 20], [[20, 21, 24], [17, 19, 21]]⟩,
  ⟨[(4, 9), (6, 10)], 2, [22, 25], [[22, 23, 26], [25, 26, 28]]⟩,
  ⟨[(0, 1), (1, 2), (4, 8), (6, 8), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9603657, 4681, 4304570953, 575834697, 559689, 137, 16969, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [16], [], [], [21], [], [27], [], [], [25, 27], [], [], [6], [], [5, 6], [], [], [3], [], [], [2, 3], [], [0], [], [0, 1], [], [9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [0, 1, 8], [2, 3, 4], [2, 3, 4, 5, 6, 7, 10, 11], [5, 6, 7], [15], [0, 1, 8, 12], [2, 3, 4, 10], [2, 3, 4, 5, 6, 7, 10, 11, 13, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 23, 24, 25, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27], [24, 25, 27], [21, 26], [16, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1698


open D1698
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1698
namespace Bench.D1703
namespace D1703
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 18), (3, 4), (3, 15), (3, 18), (4, 5), (4, 15), (4, 19), (5, 6), (5, 19), (6, 7), (6, 16), (6, 19), (7, 8), (7, 14), (7, 16), (8, 9), (8, 14), (9, 10), (9, 13), (9, 14), (10, 11), (10, 13), (10, 17), (11, 17), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 17), (14, 16), (15, 16), (15, 17), (15, 18), (15, 19), (15, 20), (16, 19), (17, 20), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [25, 26, 37], [[25, 26, 37]]⟩,
  ⟨[(1, 2)], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[(1, 3)], 1, [32, 33], [[32, 33, 37]]⟩,
  ⟨[], 1, [35, 39], [[33, 35, 39]]⟩,
  ⟨[(1, 4)], 2, [19, 21], [[19, 20, 23], [20, 21, 39]]⟩,
  ⟨[(1, 5)], 1, [34, 40], [[34, 35, 40]]⟩,
  ⟨[(3, 6)], 2, [38, 41], [[34, 36, 41], [32, 36, 38]]⟩,
  ⟨[(0, 6)], 2, [24, 29], [[24, 25, 28], [28, 29, 38]]⟩,
  ⟨[], 1, [27, 30], [[27, 29, 30]]⟩,
  ⟨[(0, 6)], 2, [31, 44], [[30, 31, 46], [41, 44, 46]]⟩,
  ⟨[(6, 7)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(6, 7)], 2, [4, 42], [[42, 44, 47], [4, 5, 47]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 42]]⟩,
  ⟨[(7, 8)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(1, 9)], 1, [16, 17], [[16, 17, 21]]⟩,
  ⟨[(3, 9)], 2, [18, 43], [[40, 43, 45], [17, 18, 45]]⟩,
  ⟨[(7, 9)], 2, [8, 13], [[12, 13, 43], [8, 9, 12]]⟩,
  ⟨[(7, 9)], 2, [11, 14], [[11, 13, 15], [14, 15, 18]]⟩,
  ⟨[(0, 6), (1, 8), (2, 8), (3, 7), (4, 9), (5, 10), (6, 7), (7, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4333324617, 38357321, 1132873, 585, 149833, 558451017, 17, 8521, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [12], [], [8], [], [], [7, 8], [], [3], [], [], [0], [], [], [0, 1], [], [], [6], [], [22], [], [], [22, 26], [], [17], [], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [22, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 21, 22, 23, 24, 25, 26, 27], [6, 22, 23, 24, 25, 26, 27], [17, 18, 20], [22, 26, 27], [17, 18], [6, 23], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [7, 8, 9], [2, 3], [7, 8, 9, 10, 11, 12], [0, 1, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [11, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1703


open D1703
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1703
noncomputable def D1674seed1_0 := weave 18 Bench.D1674.init Bench.D1677.init
noncomputable def D1674seed1_1 := weave 18 Bench.D1693.init Bench.D1695.init
noncomputable def D1674seed1_2 := weave 18 Bench.D1696.init Bench.D1697.init
noncomputable def D1674seed1_3 := weave 18 Bench.D1698.init Bench.D1703.init
noncomputable def D1674seed2_0 := weave 19 D1674seed1_0 D1674seed1_1
noncomputable def D1674seed2_1 := weave 19 D1674seed1_2 D1674seed1_3
noncomputable def D1674seed3_0 := weave 20 D1674seed2_0 D1674seed2_1
theorem D1674v0 : Verified Wide12x3.dims Wide12x3.wires D1674seed3_0 0 D1674seed3_0 := start _ _ _
theorem D1674ck7 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 7 D1674seed3_0 = true := by decide +kernel
theorem D1674v7 : Verified Wide12x3.dims Wide12x3.wires D1674seed3_0 7 (validMask Wide12x3.dims) := chunk_verified (n:=7) Wide12x3.good Wide12x3.perm D1674v0 D1674ck7
theorem D1674split3_0 : Full Wide12x2.dims Wide12x2.wires D1674seed2_0 7 ∧ Full Wide12x2.dims Wide12x2.wires D1674seed2_1 7 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D1674v7
theorem D1674split2_0 : Full Wide12x1.dims Wide12x1.wires D1674seed1_0 7 ∧ Full Wide12x1.dims Wide12x1.wires D1674seed1_1 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1674split3_0.1
theorem D1674split2_1 : Full Wide12x1.dims Wide12x1.wires D1674seed1_2 7 ∧ Full Wide12x1.dims Wide12x1.wires D1674seed1_3 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1674split3_0.2
theorem D1674split1_0 : Full gs net Bench.D1674.init 7 ∧ Full gs net Bench.D1677.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1674split2_0.1
theorem D1674split1_1 : Full gs net Bench.D1693.init 7 ∧ Full gs net Bench.D1695.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1674split2_0.2
theorem D1674split1_2 : Full gs net Bench.D1696.init 7 ∧ Full gs net Bench.D1697.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1674split2_1.1
theorem D1674split1_3 : Full gs net Bench.D1698.init 7 ∧ Full gs net Bench.D1703.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1674split2_1.2
theorem Bench.D1674.result : Certified Bench.D1674.D1674.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1674.program_ok routing D1674split1_0.1
#print axioms Bench.D1674.result
theorem Bench.D1677.result : Certified Bench.D1677.D1677.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1677.program_ok routing D1674split1_0.2
#print axioms Bench.D1677.result
theorem Bench.D1693.result : Certified Bench.D1693.D1693.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1693.program_ok routing D1674split1_1.1
#print axioms Bench.D1693.result
theorem Bench.D1695.result : Certified Bench.D1695.D1695.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1695.program_ok routing D1674split1_1.2
#print axioms Bench.D1695.result
theorem Bench.D1696.result : Certified Bench.D1696.D1696.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1696.program_ok routing D1674split1_2.1
#print axioms Bench.D1696.result
theorem Bench.D1697.result : Certified Bench.D1697.D1697.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1697.program_ok routing D1674split1_2.2
#print axioms Bench.D1697.result
theorem Bench.D1698.result : Certified Bench.D1698.D1698.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1698.program_ok routing D1674split1_3.1
#print axioms Bench.D1698.result
theorem Bench.D1703.result : Certified Bench.D1703.D1703.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1703.program_ok routing D1674split1_3.2
#print axioms Bench.D1703.result
