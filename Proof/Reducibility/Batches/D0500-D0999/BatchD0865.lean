import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0865
namespace D0865
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 13), (1, 17), (2, 3), (2, 13), (3, 4), (3, 13), (3, 15), (4, 5), (4, 15), (4, 16), (5, 6), (5, 12), (5, 16), (6, 7), (6, 12), (7, 8), (7, 12), (7, 14), (8, 9), (8, 14), (8, 18), (9, 10), (9, 18), (9, 21), (10, 11), (10, 19), (10, 21), (11, 17), (11, 19), (12, 14), (12, 16), (13, 15), (13, 17), (14, 16), (14, 18), (15, 16), (15, 17), (15, 18), (15, 20), (16, 18), (17, 19), (17, 20), (18, 20), (18, 21), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [25, 27, 30], [[25, 27, 30]]⟩,
  ⟨[], 1, [29, 49], [[29, 30, 49]]⟩,
  ⟨[(1, 3)], 1, [26, 47], [[26, 27, 47]]⟩,
  ⟨[(1, 3)], 2, [46, 48], [[46, 47, 50], [48, 49, 50]]⟩,
  ⟨[], 1, [44, 45], [[44, 45, 48]]⟩,
  ⟨[(2, 5)], 2, [28, 31], [[28, 29, 32], [31, 32, 44]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 36], [[4, 5, 36]]⟩,
  ⟨[(2, 6)], 2, [35, 42], [[40, 42, 45], [35, 36, 40]]⟩,
  ⟨[(3, 6)], 2, [41], [[41, 42, 46]]⟩,
  ⟨[(2, 6)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(3, 6)], 2, [6, 10], [[6, 7, 9], [9, 10, 35]]⟩,
  ⟨[(2, 7)], 1, [39, 43], [[39, 41, 43]]⟩,
  ⟨[(2, 8)], 2, [8, 13], [[12, 13, 39], [8, 10, 12]]⟩,
  ⟨[(1, 8)], 1, [22, 24], [[22, 24, 26]]⟩,
  ⟨[(2, 8)], 2, [23, 37], [[23, 24, 38], [37, 38, 43]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 37]]⟩,
  ⟨[(1, 9)], 2, [11, 15], [[15, 16, 34], [11, 13, 16]]⟩,
  ⟨[(1, 9), (8, 10)], 2, [19, 20], [[19, 21, 23], [20, 21, 33]]⟩,
  ⟨[(8, 9)], 2, [14, 17], [[14, 15, 18], [17, 18, 20]]⟩,
  ⟨[(0, 5), (1, 3), (2, 6), (3, 7), (4, 7), (5, 9), (6, 10), (7, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[35145, 17, 2246985, 1097, 8521, 4, 17451337, 575293769, 4398046512201, 139086153],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [20], [], [15], [], [13, 15], [], [], [11], [], [], [], [5], [], [0], [], [0, 1], [], [], [2], [], [], [9], [], [], [], [29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29], [22], [0, 1, 3], [4, 5], [13, 14, 15], [19, 20], [0, 1, 3, 4, 5, 6], [2, 7], [10, 11], [13, 14, 15, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12], [], [0, 1, 2, 3, 4, 5, 6, 7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 25, 26, 27, 28, 29], [13, 14, 15, 17, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 16], [9, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 25, 26, 27, 28, 29], [28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 25, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0865


open D0865
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0865
namespace Bench.D1620
namespace D1620
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 17), (2, 18), (3, 4), (3, 17), (4, 5), (4, 17), (4, 19), (5, 6), (5, 12), (5, 14), (5, 19), (6, 7), (6, 12), (7, 8), (7, 12), (7, 16), (8, 9), (8, 15), (8, 16), (9, 10), (9, 15), (10, 11), (10, 13), (10, 15), (11, 13), (11, 14), (11, 20), (12, 14), (12, 16), (13, 14), (13, 15), (13, 16), (14, 16), (14, 18), (14, 19), (14, 20), (15, 16), (17, 18), (17, 19), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 33], [[1, 2, 33]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 47], [[4, 5, 47]]⟩,
  ⟨[(0, 2)], 2, [32, 40], [[40, 42, 47], [32, 33, 42]]⟩,
  ⟨[], 1, [41, 46], [[40, 41, 46]]⟩,
  ⟨[(3, 4)], 1, [16, 17], [[16, 17, 41]]⟩,
  ⟨[(4, 5)], 1, [15, 34], [[15, 16, 34]]⟩,
  ⟨[(5, 6)], 1, [14, 19], [[14, 15, 19]]⟩,
  ⟨[], 1, [18, 21], [[18, 19, 21]]⟩,
  ⟨[(5, 7)], 2, [22, 39], [[21, 22, 35], [34, 35, 39]]⟩,
  ⟨[(2, 7)], 2, [31, 38], [[36, 38, 39], [31, 32, 36]]⟩,
  ⟨[(4, 8)], 1, [11, 13], [[11, 13, 17]]⟩,
  ⟨[(3, 8)], 2, [12, 44], [[12, 13, 45], [44, 45, 46]]⟩,
  ⟨[(0, 8)], 2, [3, 7], [[7, 8, 44], [3, 4, 8]]⟩,
  ⟨[(4, 9)], 1, [37, 43], [[37, 38, 43]]⟩,
  ⟨[(7, 10)], 2, [28, 30], [[29, 30, 37], [28, 29, 31]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [20, 24], [[20, 22, 25], [24, 25, 43]]⟩,
  ⟨[(0, 9), (4, 10)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(4, 9), (7, 10)], 2, [23, 26], [[23, 24, 27], [26, 27, 30]]⟩,
  ⟨[(0, 1), (1, 8), (2, 4), (3, 7), (4, 7), (5, 6), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[35401, 613698121, 68169, 18106953, 4475465, 137, 17, 8777, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [26], [], [], [10], [], [3], [], [2, 3], [], [], [], [], [13], [], [19], [], [18, 19], [], [], [], [4], [], [0], [], [], [0, 1], [7], [0, 1, 4, 5, 6, 7, 8, 14, 15, 16, 17, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [20], [16, 18, 19], [0, 1, 4, 5, 6, 8, 14, 16, 17, 18, 19, 20], [0, 1, 6], [0, 1, 4, 5, 6, 8], [16, 17, 18, 19, 20], [2, 3, 9, 10, 11, 12, 13, 21, 22], [13, 21], [2, 3, 9, 10, 11, 12, 13, 21, 22, 23, 25, 26], [4, 5], [9, 10], [2, 3, 11], [2, 3, 9, 10, 11, 12], [25, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1620


open D1620
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1620
namespace Bench.D1626
namespace D1626
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 13), (1, 2), (1, 13), (1, 16), (2, 3), (2, 16), (3, 4), (3, 16), (3, 18), (4, 5), (4, 15), (4, 17), (4, 18), (5, 6), (5, 12), (5, 15), (6, 7), (6, 12), (7, 8), (7, 12), (7, 20), (8, 9), (8, 17), (8, 20), (8, 21), (9, 10), (9, 21), (10, 11), (10, 19), (10, 21), (11, 13), (11, 14), (11, 19), (12, 15), (12, 20), (13, 14), (13, 16), (13, 18), (14, 17), (14, 18), (14, 19), (15, 17), (15, 20), (16, 18), (17, 18), (17, 19), (17, 20), (17, 21), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [40, 42, 47], [[40, 42, 47]]⟩,
  ⟨[(0, 2)], 1, [41, 46], [[40, 41, 46]]⟩,
  ⟨[(2, 3)], 1, [37, 39], [[37, 39, 41]]⟩,
  ⟨[(1, 4)], 2, [32, 34], [[33, 34, 42], [32, 33, 37]]⟩,
  ⟨[(0, 4)], 1, [49, 50], [[47, 49, 50]]⟩,
  ⟨[(0, 4)], 2, [29, 31], [[30, 31, 50], [29, 30, 34]]⟩,
  ⟨[(3, 5)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(1, 5)], 1, [38, 45], [[38, 39, 45]]⟩,
  ⟨[(1, 6)], 2, [0, 5], [[0, 2, 4], [4, 5, 38]]⟩,
  ⟨[(0, 6)], 1, [24, 26], [[24, 26, 49]]⟩,
  ⟨[(6, 7)], 1, [25, 48], [[24, 25, 48]]⟩,
  ⟨[], 1, [43, 44], [[43, 44, 48]]⟩,
  ⟨[(2, 9)], 2, [12, 14], [[13, 14, 46], [12, 13, 43]]⟩,
  ⟨[(1, 8)], 2, [8, 9], [[9, 10, 45], [8, 10, 14]]⟩,
  ⟨[(3, 8), (6, 9)], 2, [23, 27], [[27, 28, 31], [23, 26, 28]]⟩,
  ⟨[(2, 9)], 1, [35, 36], [[35, 36, 44]]⟩,
  ⟨[(1, 10)], 2, [11, 16], [[16, 17, 35], [11, 12, 17]]⟩,
  ⟨[(0, 9), (6, 10)], 2, [3, 6], [[6, 7, 9], [3, 5, 7]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [20, 21], [[21, 22, 36], [20, 22, 25]]⟩,
  ⟨[(6, 9)], 2, [15, 18], [[15, 16, 19], [18, 19, 21]]⟩,
  ⟨[(0, 5), (2, 7), (4, 5), (5, 9), (6, 10), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[67913, 4, 9270757705, 4425, 33, 8521, 1097, 1217694025, 4491593, 68454729],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [18], [], [], [5], [], [4, 5], [], [], [], [], [12], [], [], [7], [], [0], [], [0, 1], [], [], [0, 1, 2, 3, 6, 7, 8, 14, 15, 16], [3], [], [], [10], [], [], [9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29], [], [23], [6, 7], [0, 1, 2], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 28, 29], [18, 19], [4, 5, 11, 18, 19, 20], [0, 1, 2, 3, 6, 7, 8, 9, 10, 14, 15, 16, 17, 22, 23, 24, 25, 29], [0, 1, 2, 3, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 22, 23, 24, 25, 28, 29], [23, 25], [14], [0, 1, 2, 6, 7, 8], [4, 5, 11], [12, 13], [0, 1, 2, 3, 6, 7, 8, 9, 10, 14, 15, 16, 17, 22, 24], [0, 1, 2, 6, 7, 8, 14, 15], [0, 1, 2, 3, 6, 7, 8, 14, 15, 16, 17], [9, 10, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1626


open D1626
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1626
namespace Bench.D1658
namespace D1658
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 15), (1, 18), (2, 3), (2, 15), (2, 17), (3, 4), (3, 17), (4, 5), (4, 14), (4, 17), (5, 6), (5, 14), (6, 7), (6, 13), (6, 14), (7, 8), (7, 13), (7, 20), (8, 9), (8, 20), (9, 10), (9, 12), (9, 16), (9, 19), (9, 20), (10, 11), (10, 19), (11, 18), (11, 19), (12, 13), (12, 16), (12, 17), (12, 20), (13, 14), (13, 17), (13, 20), (14, 17), (15, 16), (15, 17), (15, 18), (15, 19), (16, 17), (16, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 36, 39], [[33, 36, 39]]⟩,
  ⟨[(0, 2)], 1, [35, 38], [[33, 35, 38]]⟩,
  ⟨[(1, 3)], 1, [25, 28], [[25, 28, 36]]⟩,
  ⟨[(2, 4)], 2, [26, 45], [[34, 35, 45], [25, 26, 34]]⟩,
  ⟨[], 1, [41, 42], [[41, 42, 45]]⟩,
  ⟨[(3, 5)], 2, [27, 44], [[41, 44, 46], [26, 27, 46]]⟩,
  ⟨[(4, 5)], 1, [24, 30], [[24, 27, 30]]⟩,
  ⟨[], 1, [29, 32], [[29, 30, 32]]⟩,
  ⟨[(4, 6)], 2, [31, 43], [[43, 44, 47], [31, 32, 47]]⟩,
  ⟨[(3, 7)], 1, [7, 8], [[7, 8, 42]]⟩,
  ⟨[(3, 8)], 2, [3, 5], [[4, 5, 43], [3, 4, 7]]⟩,
  ⟨[(6, 8)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(6, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 7)], 1, [22, 23], [[22, 23, 28]]⟩,
  ⟨[(0, 7)], 2, [19, 20], [[20, 21, 39], [19, 21, 23]]⟩,
  ⟨[(1, 8)], 1, [37, 40], [[37, 38, 40]]⟩,
  ⟨[(1, 9)], 2, [16, 18], [[17, 18, 37], [16, 17, 20]]⟩,
  ⟨[(3, 9)], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[(1, 9)], 2, [9, 12], [[12, 13, 40], [9, 10, 13]]⟩,
  ⟨[(3, 9)], 2, [11, 14], [[11, 12, 15], [14, 15, 18]]⟩,
  ⟨[(0, 2), (1, 6), (2, 6), (4, 9), (5, 10), (6, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[38357577, 150089, 4681, 17, 71912009, 265, 4, 139020873, 2181705],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [11], [], [14], [], [], [4], [], [], [3, 4], [], [0], [], [], [0, 1], [], [6], [], [], [9], [], [], [], [], [9, 10], [], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [18, 19], [6, 8, 9, 10, 25, 27], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 25, 26, 27], [9, 10, 25], [0, 1, 5], [0, 1, 2, 3, 4, 5, 7], [6, 8], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 22, 23, 24, 25, 26, 27], [14, 15], [11, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 24, 25, 26, 27], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1658


open D1658
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1658
namespace Bench.D1660
namespace D1660
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 18), (1, 19), (2, 3), (2, 19), (3, 4), (3, 16), (3, 19), (4, 5), (4, 14), (4, 16), (5, 6), (5, 14), (6, 7), (6, 14), (6, 17), (7, 8), (7, 17), (8, 9), (8, 15), (8, 17), (9, 10), (9, 15), (9, 20), (10, 11), (10, 20), (11, 12), (11, 13), (11, 18), (11, 20), (12, 13), (12, 14), (12, 15), (12, 20), (13, 14), (13, 16), (13, 18), (13, 19), (14, 15), (14, 16), (14, 17), (15, 17), (15, 20), (16, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 39], [[30, 31, 39]]⟩,
  ⟨[], 1, [40, 47], [[39, 40, 47]]⟩,
  ⟨[(0, 2)], 2, [0, 5], [[4, 5, 47], [0, 2, 4]]⟩,
  ⟨[(1, 3)], 1, [29, 33], [[29, 30, 33]]⟩,
  ⟨[(3, 4)], 1, [32, 36], [[29, 32, 36]]⟩,
  ⟨[(3, 5)], 1, [34, 37], [[33, 34, 37]]⟩,
  ⟨[(3, 6)], 2, [41, 45], [[34, 35, 41], [35, 36, 45]]⟩,
  ⟨[(0, 5), (3, 6)], 2, [42, 46], [[37, 38, 42], [38, 40, 46]]⟩,
  ⟨[(5, 6)], 1, [12, 13], [[12, 13, 42]]⟩,
  ⟨[(5, 6)], 2, [8, 10], [[9, 10, 46], [8, 9, 13]]⟩,
  ⟨[(1, 6)], 2, [3, 6], [[6, 7, 10], [3, 5, 7]]⟩,
  ⟨[(3, 7)], 1, [25, 26], [[25, 26, 45]]⟩,
  ⟨[(4, 7)], 2, [24, 27], [[24, 26, 28], [27, 28, 32]]⟩,
  ⟨[(0, 8)], 1, [43, 44], [[41, 43, 44]]⟩,
  ⟨[(4, 8)], 2, [21, 23], [[21, 22, 25], [22, 23, 44]]⟩,
  ⟨[(4, 9)], 1, [17, 18], [[17, 18, 43]]⟩,
  ⟨[(5, 10)], 2, [11, 14], [[14, 15, 17], [11, 12, 15]]⟩,
  ⟨[(4, 9), (5, 10)], 2, [16, 19], [[19, 20, 23], [16, 18, 20]]⟩,
  ⟨[(0, 2), (1, 6), (2, 3), (3, 6), (6, 9), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[690571593, 1227442505, 4425, 4802889, 585, 280905, 4, 33, 69814601],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [24], [], [], [12], [], [], [11, 12], [], [], [14], [], [3], [], [2, 3], [], [], [1], [], [], [0, 1], [], [5], [], [], [8], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [8, 9], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18, 19, 21], [5, 8, 9, 10, 19, 21], [8, 9, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 6, 7], [14, 15], [2, 3, 4], [0, 1, 6], [5, 10], [11, 12, 13], [23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1660


open D1660
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1660
namespace Bench.D1661
namespace D1661
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (1, 2), (1, 13), (1, 19), (2, 3), (2, 18), (2, 19), (3, 4), (3, 18), (4, 5), (4, 17), (4, 18), (5, 6), (5, 12), (5, 17), (6, 7), (6, 12), (7, 8), (7, 12), (7, 16), (7, 20), (8, 9), (8, 20), (9, 10), (9, 14), (9, 15), (9, 20), (10, 11), (10, 14), (11, 13), (11, 14), (12, 16), (12, 17), (13, 14), (13, 19), (14, 15), (14, 19), (15, 16), (15, 19), (15, 20), (16, 17), (16, 19), (16, 20), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[], 1, [5, 36], [[4, 5, 36]]⟩,
  ⟨[(0, 2)], 2, [32, 38], [[35, 36, 38], [31, 32, 35]]⟩,
  ⟨[], 1, [37, 40], [[37, 38, 40]]⟩,
  ⟨[], 1, [39, 43], [[39, 40, 43]]⟩,
  ⟨[(3, 5)], 1, [26, 27], [[26, 27, 37]]⟩,
  ⟨[(4, 5)], 2, [28, 44], [[39, 41, 44], [27, 28, 41]]⟩,
  ⟨[(2, 5), (4, 6)], 2, [25, 29], [[29, 30, 32], [25, 26, 30]]⟩,
  ⟨[(4, 6)], 1, [21, 22], [[21, 22, 44]]⟩,
  ⟨[(6, 7)], 1, [20, 33], [[20, 21, 33]]⟩,
  ⟨[(3, 7)], 2, [34, 46], [[42, 43, 46], [33, 34, 42]]⟩,
  ⟨[(2, 7), (6, 8)], 2, [19, 23], [[19, 22, 24], [23, 24, 28]]⟩,
  ⟨[(6, 8)], 1, [45, 47], [[45, 46, 47]]⟩,
  ⟨[(0, 8)], 2, [3, 7], [[7, 8, 47], [3, 5, 8]]⟩,
  ⟨[(0, 9)], 1, [12, 13], [[12, 13, 45]]⟩,
  ⟨[(2, 10)], 2, [11, 15], [[11, 12, 16], [15, 16, 34]]⟩,
  ⟨[(0, 9), (2, 10)], 2, [6, 9], [[9, 10, 13], [6, 7, 10]]⟩,
  ⟨[(2, 9), (3, 10)], 2, [14, 17], [[14, 15, 18], [17, 18, 20]]⟩,
  ⟨[(0, 1), (1, 8), (4, 8), (5, 9), (6, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[35401, 4, 76171849, 143280713, 2247241, 4681, 137, 33, 4344393],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [26], [], [], [], [8], [], [3], [], [], [2, 3], [], [], [4], [], [0], [], [0, 1], [], [], [], [10], [], [], [], [10, 11], [], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [16, 17], [0, 1, 14], [4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 25, 26], [25, 26], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22], [10, 11, 15, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 21], [10, 11, 19], [0, 1, 4, 5, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14], [15], [2, 3, 6], [2, 3, 6, 7, 8, 9], [7, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1661


open D1661
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1661
namespace Bench.D1665
namespace D1665
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 14), (1, 2), (1, 13), (1, 14), (1, 17), (2, 3), (2, 13), (2, 20), (3, 4), (3, 20), (4, 5), (4, 15), (4, 20), (5, 6), (5, 15), (6, 7), (6, 15), (6, 19), (7, 8), (7, 12), (7, 19), (8, 9), (8, 12), (8, 16), (9, 10), (9, 16), (9, 18), (10, 11), (10, 18), (11, 14), (11, 18), (12, 13), (12, 16), (12, 19), (13, 15), (13, 16), (13, 17), (13, 19), (13, 20), (14, 17), (14, 18), (15, 19), (15, 20), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [32, 42], [[31, 32, 42]]⟩,
  ⟨[], 1, [41, 47], [[41, 42, 47]]⟩,
  ⟨[(0, 3)], 2, [0, 6], [[0, 2, 5], [5, 6, 41]]⟩,
  ⟨[(0, 3)], 1, [45, 46], [[45, 46, 47]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 46]]⟩,
  ⟨[(1, 4)], 2, [26, 29], [[26, 28, 30], [29, 30, 32]]⟩,
  ⟨[(0, 4), (3, 5)], 2, [4, 37], [[37, 38, 45], [4, 6, 38]]⟩,
  ⟨[(1, 5)], 1, [23, 25], [[23, 25, 27]]⟩,
  ⟨[(1, 5)], 2, [24, 33], [[33, 34, 37], [24, 25, 34]]⟩,
  ⟨[(5, 6)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[(5, 6)], 2, [22, 39], [[21, 22, 35], [33, 35, 39]]⟩,
  ⟨[(6, 7)], 1, [17, 19], [[17, 19, 22]]⟩,
  ⟨[(6, 7)], 2, [18, 36], [[36, 39, 43], [18, 19, 43]]⟩,
  ⟨[], 1, [40, 44], [[36, 40, 44]]⟩,
  ⟨[(4, 9)], 2, [3, 9], [[8, 9, 40], [3, 4, 8]]⟩,
  ⟨[], 1, [7, 11], [[7, 9, 11]]⟩,
  ⟨[(4, 9)], 2, [10, 13], [[10, 11, 14], [13, 14, 44]]⟩,
  ⟨[(7, 9)], 2, [12, 15], [[15, 16, 18], [12, 13, 16]]⟩,
  ⟨[(0, 2), (1, 8), (2, 4), (3, 7), (4, 9), (5, 10), (7, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2266249, 17, 4, 9353, 34772105, 65, 278041737, 562313, 521],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [23], [], [], [6], [], [], [4], [], [], [2, 4], [], [1], [], [0, 1], [], [], [], [10], [], [13], [], [], [16], [], [], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [13, 15], [10, 11], [2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [5, 6], [23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25], [0, 1, 9], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18], [16, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1665


open D1665
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1665
namespace Bench.D1670
namespace D1670
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 18), (3, 4), (3, 16), (3, 18), (4, 5), (4, 14), (4, 16), (5, 6), (5, 14), (5, 19), (6, 7), (6, 19), (7, 8), (7, 13), (7, 19), (8, 9), (8, 13), (8, 15), (9, 10), (9, 15), (10, 11), (10, 12), (10, 15), (11, 12), (11, 17), (11, 20), (12, 14), (12, 15), (12, 17), (13, 14), (13, 15), (13, 19), (14, 15), (14, 16), (14, 17), (14, 19), (16, 17), (16, 18), (17, 18), (17, 20), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 47], [[4, 5, 47]]⟩,
  ⟨[(0, 2)], 2, [31, 45], [[45, 46, 47], [31, 32, 46]]⟩,
  ⟨[], 1, [43, 44], [[43, 44, 45]]⟩,
  ⟨[(3, 4)], 1, [40, 41], [[40, 41, 43]]⟩,
  ⟨[(3, 5)], 1, [9, 10], [[9, 10, 44]]⟩,
  ⟨[(4, 6)], 2, [8, 12], [[8, 9, 13], [12, 13, 40]]⟩,
  ⟨[(2, 5), (3, 6)], 2, [30, 33], [[30, 31, 35], [33, 35, 41]]⟩,
  ⟨[], 1, [34, 39], [[33, 34, 39]]⟩,
  ⟨[(5, 7)], 2, [27, 29], [[27, 28, 30], [28, 29, 34]]⟩,
  ⟨[(3, 7)], 1, [11, 15], [[11, 12, 15]]⟩,
  ⟨[(5, 8)], 1, [36, 37], [[36, 37, 39]]⟩,
  ⟨[(5, 9)], 2, [16, 38], [[36, 38, 42], [15, 16, 42]]⟩,
  ⟨[(5, 9)], 1, [23, 24], [[23, 24, 37]]⟩,
  ⟨[(3, 9)], 2, [22, 25], [[22, 24, 26], [25, 26, 29]]⟩,
  ⟨[(0, 9), (4, 10)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [19, 21], [[19, 20, 23], [20, 21, 38]]⟩,
  ⟨[(8, 9)], 2, [14, 17], [[17, 18, 21], [14, 16, 18]]⟩,
  ⟨[(0, 1), (1, 3), (2, 5), (3, 5), (4, 7), (5, 9), (6, 10), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[306858313, 1198409, 4425, 17451337, 585, 2320124233, 17, 67913, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [26], [], [5], [], [], [4, 5], [], [], [18], [], [12], [], [], [1], [], [], [0, 1], [], [2], [], [], [6], [], [], [6, 7], [13], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 14, 15], [6, 7, 14], [13, 16], [0, 1, 3, 9, 10, 12], [2, 8], [0, 1, 3], [0, 1, 2, 3, 8, 9, 10, 11, 12], [18, 19], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [10, 12], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21], [4, 5, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26], [25, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1670


open D1670
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1670
noncomputable def D0865seed1_0 := weave 18 Bench.D0865.init Bench.D1620.init
noncomputable def D0865seed1_1 := weave 18 Bench.D1626.init Bench.D1658.init
noncomputable def D0865seed1_2 := weave 18 Bench.D1660.init Bench.D1661.init
noncomputable def D0865seed1_3 := weave 18 Bench.D1665.init Bench.D1670.init
noncomputable def D0865seed2_0 := weave 19 D0865seed1_0 D0865seed1_1
noncomputable def D0865seed2_1 := weave 19 D0865seed1_2 D0865seed1_3
noncomputable def D0865seed3_0 := weave 20 D0865seed2_0 D0865seed2_1
theorem D0865v0 : Verified Wide12x3.dims Wide12x3.wires D0865seed3_0 0 D0865seed3_0 := start _ _ _
theorem D0865ck7 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 7 D0865seed3_0 = true := by decide +kernel
theorem D0865v7 : Verified Wide12x3.dims Wide12x3.wires D0865seed3_0 7 (validMask Wide12x3.dims) := chunk_verified (n:=7) Wide12x3.good Wide12x3.perm D0865v0 D0865ck7
theorem D0865split3_0 : Full Wide12x2.dims Wide12x2.wires D0865seed2_0 7 ∧ Full Wide12x2.dims Wide12x2.wires D0865seed2_1 7 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0865v7
theorem D0865split2_0 : Full Wide12x1.dims Wide12x1.wires D0865seed1_0 7 ∧ Full Wide12x1.dims Wide12x1.wires D0865seed1_1 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0865split3_0.1
theorem D0865split2_1 : Full Wide12x1.dims Wide12x1.wires D0865seed1_2 7 ∧ Full Wide12x1.dims Wide12x1.wires D0865seed1_3 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0865split3_0.2
theorem D0865split1_0 : Full gs net Bench.D0865.init 7 ∧ Full gs net Bench.D1620.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0865split2_0.1
theorem D0865split1_1 : Full gs net Bench.D1626.init 7 ∧ Full gs net Bench.D1658.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0865split2_0.2
theorem D0865split1_2 : Full gs net Bench.D1660.init 7 ∧ Full gs net Bench.D1661.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0865split2_1.1
theorem D0865split1_3 : Full gs net Bench.D1665.init 7 ∧ Full gs net Bench.D1670.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0865split2_1.2
theorem Bench.D0865.result : Certified Bench.D0865.D0865.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0865.program_ok routing D0865split1_0.1
#print axioms Bench.D0865.result
theorem Bench.D1620.result : Certified Bench.D1620.D1620.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1620.program_ok routing D0865split1_0.2
#print axioms Bench.D1620.result
theorem Bench.D1626.result : Certified Bench.D1626.D1626.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1626.program_ok routing D0865split1_1.1
#print axioms Bench.D1626.result
theorem Bench.D1658.result : Certified Bench.D1658.D1658.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1658.program_ok routing D0865split1_1.2
#print axioms Bench.D1658.result
theorem Bench.D1660.result : Certified Bench.D1660.D1660.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1660.program_ok routing D0865split1_2.1
#print axioms Bench.D1660.result
theorem Bench.D1661.result : Certified Bench.D1661.D1661.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1661.program_ok routing D0865split1_2.2
#print axioms Bench.D1661.result
theorem Bench.D1665.result : Certified Bench.D1665.D1665.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1665.program_ok routing D0865split1_3.1
#print axioms Bench.D1665.result
theorem Bench.D1670.result : Certified Bench.D1670.D1670.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1670.program_ok routing D0865split1_3.2
#print axioms Bench.D1670.result
