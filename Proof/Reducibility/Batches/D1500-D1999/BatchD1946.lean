import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D1946
namespace D1946
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 18), (3, 4), (3, 16), (3, 18), (4, 5), (4, 12), (4, 16), (5, 6), (5, 12), (6, 7), (6, 12), (6, 17), (7, 8), (7, 17), (8, 9), (8, 14), (8, 17), (8, 19), (9, 10), (9, 19), (9, 21), (10, 11), (10, 21), (11, 13), (11, 20), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 15), (13, 16), (13, 18), (13, 20), (13, 21), (14, 15), (14, 17), (14, 19), (15, 19), (15, 21), (16, 18), (18, 20), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 49], [[4, 5, 49]]⟩,
  ⟨[(0, 2)], 2, [30, 40], [[30, 31, 41], [40, 41, 49]]⟩,
  ⟨[], 1, [39, 48], [[39, 40, 48]]⟩,
  ⟨[(3, 4)], 1, [33, 36], [[33, 36, 39]]⟩,
  ⟨[(4, 5)], 1, [35, 38], [[33, 35, 38]]⟩,
  ⟨[(2, 5)], 2, [32, 47], [[38, 42, 47], [30, 32, 42]]⟩,
  ⟨[(2, 6)], 1, [34, 43], [[34, 35, 43]]⟩,
  ⟨[(2, 6)], 2, [45, 50], [[46, 47, 50], [43, 45, 46]]⟩,
  ⟨[(6, 7)], 1, [22, 24], [[22, 24, 45]]⟩,
  ⟨[(6, 7)], 2, [21, 27], [[21, 24, 26], [26, 27, 50]]⟩,
  ⟨[(5, 7)], 2, [25, 28], [[28, 29, 32], [25, 27, 29]]⟩,
  ⟨[(2, 7), (6, 8)], 2, [23, 37], [[34, 37, 44], [22, 23, 44]]⟩,
  ⟨[(3, 8)], 1, [9, 10], [[9, 10, 48]]⟩,
  ⟨[(0, 8)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(0, 8), (4, 9)], 2, [8, 12], [[12, 13, 36], [8, 9, 13]]⟩,
  ⟨[(3, 9)], 1, [17, 18], [[17, 18, 37]]⟩,
  ⟨[(7, 9)], 2, [16, 19], [[16, 18, 20], [19, 20, 23]]⟩,
  ⟨[(3, 9), (7, 10)], 2, [11, 14], [[14, 15, 17], [11, 12, 15]]⟩,
  ⟨[(0, 1), (2, 4), (3, 8), (4, 9), (5, 10), (6, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4425, 1378437449, 4802889, 34359742793, 585, 280905, 17, 17385801, 4, 136923465],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [28], [], [7], [], [], [7, 8], [], [], [6], [], [1], [], [0, 1], [], [], [2], [], [], [2, 3], [], [], [14], [], [], [13], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [12, 13], [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 10, 11], [], [5, 6], [0, 1, 4], [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28], [12, 13, 21], [0, 1, 2, 3, 4, 10, 11, 19], [2, 3, 11], [16], [0, 1, 2, 3, 4, 10, 11, 16, 18, 19], [0, 1, 2, 3, 4, 10, 11, 14, 15, 16, 17, 18, 19], [7, 8, 9], [27, 28], [14, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1946


open D1946
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1946
namespace Bench.D1947
namespace D1947
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 13), (1, 18), (1, 20), (2, 3), (2, 18), (2, 21), (3, 4), (3, 19), (3, 21), (4, 5), (4, 17), (4, 19), (5, 6), (5, 17), (6, 7), (6, 14), (6, 17), (7, 8), (7, 14), (8, 9), (8, 14), (8, 15), (9, 10), (9, 12), (9, 15), (10, 11), (10, 12), (11, 12), (11, 20), (12, 13), (12, 15), (12, 20), (13, 15), (13, 18), (13, 20), (14, 15), (14, 17), (15, 16), (15, 17), (15, 18), (16, 17), (16, 18), (16, 19), (16, 21), (17, 19), (18, 21), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [8, 9, 49], [[8, 9, 49]]⟩,
  ⟨[(1, 2)], 1, [7, 12], [[7, 9, 12]]⟩,
  ⟨[], 1, [11, 50], [[11, 12, 50]]⟩,
  ⟨[(1, 3)], 2, [45, 46], [[45, 47, 49], [46, 47, 50]]⟩,
  ⟨[(3, 4)], 1, [41, 43], [[41, 43, 45]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 43]]⟩,
  ⟨[(5, 6)], 1, [33, 34], [[33, 34, 36]]⟩,
  ⟨[(6, 7)], 1, [35, 38], [[33, 35, 38]]⟩,
  ⟨[(5, 7)], 2, [5, 6], [[4, 5, 37], [4, 6, 38]]⟩,
  ⟨[(0, 8)], 2, [3], [[3, 5, 8]]⟩,
  ⟨[(6, 7)], 1, [27, 28], [[27, 28, 34]]⟩,
  ⟨[(7, 8)], 1, [26, 30], [[26, 27, 30]]⟩,
  ⟨[(5, 8)], 2, [29, 32], [[29, 30, 31], [31, 32, 35]]⟩,
  ⟨[(3, 8), (4, 9)], 2, [42, 48], [[41, 42, 44], [44, 46, 48]]⟩,
  ⟨[(4, 9)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(0, 8)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(1, 7), (4, 8)], 2, [10, 14], [[14, 15, 48], [10, 11, 15]]⟩,
  ⟨[(0, 8)], 1, [39, 40], [[39, 40, 42]]⟩,
  ⟨[(1, 9)], 2, [23, 24], [[24, 25, 39], [23, 25, 28]]⟩,
  ⟨[(1, 9)], 1, [19, 20], [[19, 20, 40]]⟩,
  ⟨[(0, 9)], 2, [13, 16], [[16, 17, 20], [13, 14, 17]]⟩,
  ⟨[(0, 9), (1, 10)], 2, [18, 21], [[21, 22, 24], [18, 19, 22]]⟩,
  ⟨[(0, 4), (1, 6), (3, 7), (5, 6), (6, 9), (7, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145040521, 17, 599177, 35988617, 2199059244169, 17545, 33, 2185, 4, 521],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [10], [], [18], [], [], [], [28], [], [], [9], [], [3], [], [], [2, 3], [], [1], [], [0, 1], [], [], [], [6], [], [16], [14, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29], [6, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 18, 19, 23, 24, 25, 26, 27, 28, 29], [19], [10, 20], [0, 1, 5], [2, 3, 4], [], [0, 1, 2, 3, 4, 5, 7], [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 18, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 7, 12], [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 18, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13], [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 26, 27, 28], [8, 9], [18, 29], [27, 28]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1947


open D1947
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1947
namespace Bench.D1953
namespace D1953
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 18), (1, 21), (2, 3), (2, 18), (3, 4), (3, 17), (3, 18), (4, 5), (4, 16), (4, 17), (5, 6), (5, 16), (5, 19), (6, 7), (6, 19), (7, 8), (7, 15), (7, 19), (8, 9), (8, 14), (8, 15), (9, 10), (9, 12), (9, 14), (10, 11), (10, 12), (10, 20), (11, 20), (11, 21), (12, 13), (12, 14), (12, 20), (13, 14), (13, 18), (13, 20), (13, 21), (14, 15), (14, 16), (14, 17), (14, 18), (15, 16), (15, 19), (16, 17), (16, 19), (17, 18), (18, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 37, 43], [[36, 37, 43]]⟩,
  ⟨[(0, 2)], 1, [33, 34], [[33, 34, 36]]⟩,
  ⟨[(1, 3)], 1, [39, 49], [[37, 39, 49]]⟩,
  ⟨[(2, 4)], 2, [35, 50], [[38, 39, 50], [33, 35, 38]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 50]]⟩,
  ⟨[(3, 5)], 2, [28, 29], [[29, 30, 35], [28, 30, 31]]⟩,
  ⟨[(3, 5)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(2, 4)], 2, [0, 4], [[4, 5, 49], [0, 2, 5]]⟩,
  ⟨[(1, 4), (3, 5)], 2, [25, 27], [[25, 26, 29], [26, 27, 34]]⟩,
  ⟨[(0, 5)], 1, [42, 48], [[42, 43, 48]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 48]]⟩,
  ⟨[(3, 6)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(0, 7)], 1, [22, 23], [[22, 23, 27]]⟩,
  ⟨[], 1, [24, 40], [[23, 24, 40]]⟩,
  ⟨[(5, 8)], 2, [44, 46], [[40, 41, 44], [41, 42, 46]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 46]]⟩,
  ⟨[(9, 10)], 1, [11, 15], [[11, 12, 15]]⟩,
  ⟨[(8, 10)], 2, [16, 45], [[15, 16, 47], [44, 45, 47]]⟩,
  ⟨[(3, 10), (9, 11)], 2, [8], [[8, 9, 13]]⟩,
  ⟨[(5, 10)], 2, [19, 21], [[20, 21, 45], [19, 20, 24]]⟩,
  ⟨[(3, 9)], 2, [14, 17], [[14, 16, 18], [17, 18, 21]]⟩,
  ⟨[(0, 1), (1, 6), (2, 6), (3, 5), (4, 8), (5, 9), (6, 10), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[71977289, 8661911881, 9062729, 1198409, 4425, 585, 17, 67913, 1112164681, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [20], [], [14], [], [], [13, 14], [], [], [4], [], [7], [], [], [0], [], [], [0, 1], [], [], [3], [], [], [12], [], [17], [], [23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29], [], [12, 18], [17, 22], [12, 18, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 28, 29], [17, 22, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 27, 28, 29], [3, 11], [0, 1, 2, 3, 5, 6, 7, 9, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16], [0, 1, 2, 5, 6, 7], [0, 1, 2], [4, 8], [5, 7], [13, 14, 15], [19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1953


open D1953
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1953
namespace Bench.D1955
namespace D1955
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 13), (1, 21), (2, 3), (2, 12), (2, 13), (3, 4), (3, 12), (3, 20), (4, 5), (4, 17), (4, 18), (4, 20), (5, 6), (5, 17), (6, 7), (6, 16), (6, 17), (7, 8), (7, 16), (8, 9), (8, 15), (8, 16), (9, 10), (9, 15), (9, 19), (10, 11), (10, 19), (11, 19), (11, 21), (12, 13), (12, 14), (12, 19), (12, 20), (13, 19), (13, 21), (14, 15), (14, 18), (14, 19), (14, 20), (15, 16), (15, 17), (15, 18), (15, 19), (16, 17), (17, 18), (18, 20), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 4, 8], [[3, 4, 8]]⟩,
  ⟨[], 1, [7, 33], [[7, 8, 33]]⟩,
  ⟨[], 1, [35, 37], [[33, 35, 37]]⟩,
  ⟨[(1, 3)], 2, [5, 50], [[4, 5, 38], [37, 38, 50]]⟩,
  ⟨[(1, 4)], 1, [34, 41], [[34, 35, 41]]⟩,
  ⟨[], 1, [39, 46], [[39, 41, 46]]⟩,
  ⟨[(5, 6)], 1, [40, 45], [[39, 40, 45]]⟩,
  ⟨[(4, 7)], 2, [36, 49], [[40, 42, 49], [34, 36, 42]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 49]]⟩,
  ⟨[(4, 8)], 2, [13, 44], [[13, 14, 48], [44, 45, 48]]⟩,
  ⟨[(2, 7), (6, 8)], 2, [6, 11], [[10, 11, 36], [6, 7, 10]]⟩,
  ⟨[(1, 8)], 1, [31, 32], [[31, 32, 50]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(3, 8)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(6, 8)], 1, [43, 47], [[43, 44, 47]]⟩,
  ⟨[(8, 9)], 1, [24, 25], [[24, 25, 43]]⟩,
  ⟨[(5, 10)], 2, [23, 28], [[23, 24, 27], [27, 28, 46]]⟩,
  ⟨[(1, 9), (4, 10)], 2, [9], [[9, 11, 15]]⟩,
  ⟨[(3, 8), (4, 9)], 2, [26, 29], [[29, 30, 31], [26, 28, 30]]⟩,
  ⟨[(5, 9)], 1, [21, 22], [[21, 22, 25]]⟩,
  ⟨[(3, 9)], 2, [18, 20], [[18, 19, 22], [19, 20, 47]]⟩,
  ⟨[(2, 9)], 2, [12, 16], [[12, 13, 17], [16, 17, 20]]⟩,
  ⟨[(0, 6), (1, 6), (2, 7), (3, 4), (4, 9), (5, 10), (6, 7), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 17, 17179869321, 19206729, 594505, 8777, 16969, 279253577, 2121, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [12], [], [], [29], [], [16], [], [], [], [], [7], [], [0], [], [], [0, 1], [], [2], [], [], [2, 4], [], [8], [], [], [6], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [28, 29], [], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [15, 16], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29], [12, 25], [0, 1, 2, 3, 4, 7, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22], [7, 15, 16, 19, 20, 21], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23], [15, 16, 21], [2, 4, 10], [0, 1, 2, 3, 4, 10, 11], [0, 1, 2, 3, 4, 10, 11, 17, 18], [8, 9], [0, 1, 3], [17], [7, 19], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1955


open D1955
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1955
namespace Bench.D1956
namespace D1956
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 15), (1, 19), (1, 21), (2, 3), (2, 19), (2, 20), (3, 4), (3, 14), (3, 20), (4, 5), (4, 14), (5, 6), (5, 13), (5, 14), (6, 7), (6, 13), (7, 8), (7, 13), (7, 18), (8, 9), (8, 17), (8, 18), (9, 10), (9, 17), (10, 11), (10, 16), (10, 17), (11, 16), (11, 21), (12, 14), (12, 15), (12, 18), (12, 19), (12, 20), (13, 14), (13, 18), (14, 18), (14, 20), (15, 16), (15, 18), (15, 19), (15, 21), (16, 17), (16, 18), (16, 21), (17, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [8, 9, 50], [[8, 9, 50]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 50]]⟩,
  ⟨[(2, 3)], 1, [34, 44], [[34, 36, 44]]⟩,
  ⟨[(0, 3)], 2, [3, 4], [[4, 5, 44], [3, 5, 8]]⟩,
  ⟨[(2, 4)], 1, [33, 41], [[33, 37, 41]]⟩,
  ⟨[(0, 5)], 2, [40, 43], [[33, 35, 40], [34, 35, 43]]⟩,
  ⟨[], 1, [42, 47], [[42, 43, 47]]⟩,
  ⟨[(2, 6)], 2, [6, 48], [[42, 45, 48], [4, 6, 45]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 48]]⟩,
  ⟨[(2, 7)], 1, [46, 49], [[46, 47, 49]]⟩,
  ⟨[(6, 8)], 2, [28, 30], [[29, 30, 46], [28, 29, 31]]⟩,
  ⟨[(2, 8)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(5, 7)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(2, 7)], 1, [26, 27], [[26, 27, 30]]⟩,
  ⟨[(6, 7)], 2, [23, 25], [[23, 24, 27], [24, 25, 49]]⟩,
  ⟨[(4, 8)], 1, [38, 39], [[38, 39, 40]]⟩,
  ⟨[(4, 8)], 2, [20, 21], [[21, 22, 39], [20, 22, 25]]⟩,
  ⟨[(0, 8), (1, 9)], 2, [7, 11], [[11, 12, 41], [7, 9, 12]]⟩,
  ⟨[(4, 9)], 1, [16, 17], [[16, 17, 38]]⟩,
  ⟨[(1, 10)], 2, [15, 18], [[18, 19, 21], [15, 16, 19]]⟩,
  ⟨[(1, 9), (4, 10)], 2, [10, 13], [[10, 11, 14], [13, 14, 17]]⟩,
  ⟨[(0, 2), (1, 3), (2, 8), (3, 9), (4, 10), (5, 9), (6, 10), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[8589936777, 74889, 2185, 17, 613721225, 18130057, 4498569, 33, 521, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [13], [], [26], [], [], [], [6], [], [0], [], [], [0, 1], [], [3], [], [2, 3], [], [], [], [8], [], [10], [], [], [10, 12], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [5, 6, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 7, 9, 22], [5, 6, 24, 26, 28, 29], [5, 6, 24], [0, 1, 4], [2, 3, 7], [0, 1, 2, 3, 4, 7, 9], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 9, 22, 23, 24, 25, 26, 27, 28, 29], [25], [13, 20], [10, 12, 15], [8, 10, 11, 12, 15, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [8, 11], [26, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1956


open D1956
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1956
namespace Bench.D1957
namespace D1957
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 20), (1, 21), (2, 3), (2, 20), (3, 4), (3, 12), (3, 20), (4, 5), (4, 12), (4, 13), (5, 6), (5, 13), (6, 7), (6, 13), (6, 16), (7, 8), (7, 16), (8, 9), (8, 16), (8, 17), (9, 10), (9, 15), (9, 17), (10, 11), (10, 14), (10, 15), (10, 19), (11, 19), (11, 21), (12, 13), (12, 14), (12, 18), (12, 19), (12, 20), (12, 21), (13, 16), (13, 17), (13, 18), (14, 15), (14, 18), (14, 19), (15, 17), (15, 18), (16, 17), (17, 18), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 35, 41], [[33, 35, 41]]⟩,
  ⟨[(1, 2)], 1, [34, 43], [[34, 35, 43]]⟩,
  ⟨[], 1, [42, 46], [[42, 43, 46]]⟩,
  ⟨[(1, 3)], 2, [40, 45], [[40, 41, 48], [45, 46, 48]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 45]]⟩,
  ⟨[(1, 5)], 2, [24, 28], [[24, 25, 29], [28, 29, 42]]⟩,
  ⟨[(3, 5)], 1, [39, 47], [[39, 40, 47]]⟩,
  ⟨[(1, 5)], 2, [21, 22], [[22, 23, 47], [21, 23, 26]]⟩,
  ⟨[(2, 5), (3, 6)], 2, [30, 36], [[34, 36, 44], [28, 30, 44]]⟩,
  ⟨[(5, 6)], 1, [27, 31], [[27, 30, 31]]⟩,
  ⟨[(5, 6)], 2, [32, 38], [[31, 32, 49], [36, 38, 49]]⟩,
  ⟨[(6, 7)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(6, 7)], 1, [37, 50], [[37, 38, 50]]⟩,
  ⟨[(6, 7)], 2, [0, 4], [[4, 5, 50], [0, 2, 5]]⟩,
  ⟨[(6, 8)], 1, [9, 10], [[9, 10, 37]]⟩,
  ⟨[(6, 8)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(0, 8), (6, 9)], 2, [8, 13], [[8, 9, 12], [12, 13, 33]]⟩,
  ⟨[], 1, [11, 15], [[11, 13, 15]]⟩,
  ⟨[(1, 9)], 2, [14, 18], [[14, 15, 17], [17, 18, 39]]⟩,
  ⟨[(3, 9)], 2, [16, 19], [[16, 18, 20], [19, 20, 22]]⟩,
  ⟨[(0, 7), (1, 7), (2, 6), (3, 8), (4, 7), (5, 8), (6, 9), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 8521, 287918409, 36260169, 280905, 8997193, 34359738953, 1093224777, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [11], [], [7], [], [], [7, 8], [], [5], [], [], [4], [], [2, 4], [], [], [0], [], [0, 1], [], [], [], [20], [], [], [22], [], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [5, 6], [0, 1, 2, 3, 4, 5, 6, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [0, 1, 2, 3, 4, 5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [7, 8, 9], [7, 8, 9, 10, 11, 12], [2, 3, 4], [0, 1, 2, 3, 4, 19, 21], [5, 6, 29], [22, 23], [0, 1, 2, 3, 4, 5, 6, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29], [18], [20, 24], [0, 1, 2, 3, 4, 5, 6, 19, 20, 21, 24, 25, 26, 29], [0, 1, 19], [0, 1, 2, 3, 4, 5, 6, 19, 21, 25, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [10, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1957


open D1957
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1957
namespace Bench.D1958
namespace D1958
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 15), (1, 17), (2, 3), (2, 15), (3, 4), (3, 12), (3, 15), (4, 5), (4, 12), (4, 16), (5, 6), (5, 16), (6, 7), (6, 16), (6, 18), (7, 8), (7, 18), (7, 19), (8, 9), (8, 19), (9, 10), (9, 19), (9, 20), (10, 11), (10, 20), (10, 21), (11, 14), (11, 17), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 18), (13, 20), (13, 21), (14, 17), (14, 21), (15, 17), (16, 18), (18, 19), (18, 20), (19, 20), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 5, 45], [[4, 5, 45]]⟩,
  ⟨[(0, 2)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(0, 3)], 2, [9, 37], [[35, 37, 45], [9, 10, 35]]⟩,
  ⟨[], 1, [34, 43], [[34, 37, 43]]⟩,
  ⟨[(4, 5)], 1, [33, 39], [[33, 34, 39]]⟩,
  ⟨[], 1, [42, 44], [[39, 42, 44]]⟩,
  ⟨[(4, 6)], 2, [31, 32], [[30, 31, 43], [30, 32, 44]]⟩,
  ⟨[(6, 7)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(1, 6)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(4, 6)], 1, [41, 50], [[41, 42, 50]]⟩,
  ⟨[(1, 6)], 2, [27, 28], [[28, 29, 50], [27, 29, 32]]⟩,
  ⟨[(1, 6), (5, 7)], 2, [38, 48], [[40, 41, 48], [33, 38, 40]]⟩,
  ⟨[], 1, [47, 49], [[47, 48, 49]]⟩,
  ⟨[(5, 7)], 2, [24, 25], [[25, 26, 49], [24, 26, 28]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 25]]⟩,
  ⟨[(5, 8)], 2, [19, 20], [[20, 21, 47], [19, 21, 23]]⟩,
  ⟨[(3, 9)], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(6, 9)], 2, [13, 46], [[12, 13, 36], [36, 38, 46]]⟩,
  ⟨[(3, 9)], 2, [16, 17], [[17, 18, 46], [16, 18, 20]]⟩,
  ⟨[(3, 9)], 2, [11, 14], [[11, 13, 15], [14, 15, 17]]⟩,
  ⟨[(0, 4), (1, 2), (2, 4), (3, 6), (4, 9), (5, 10), (7, 8), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 8589935177, 1229539657, 17, 8521, 4, 280905, 2181449, 71911753, 558451017],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [18], [], [28], [], [], [27, 28], [], [6], [], [], [0], [], [0, 1], [], [], [3], [], [], [8], [], [8, 9], [], [], [11], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [16], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23], [26, 27, 28], [4, 6], [18, 25, 26, 27, 28, 29], [0, 1, 2, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22], [0, 1, 2, 4, 5, 6, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29], [16, 21], [18, 29], [0, 1, 2], [3, 7], [3, 7, 8, 9, 10, 12], [8, 9, 10], [11, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1958


open D1958
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1958
namespace Bench.D2045
namespace D2045
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 14), (1, 19), (2, 3), (2, 14), (2, 20), (2, 21), (3, 4), (3, 21), (4, 5), (4, 13), (4, 21), (5, 6), (5, 12), (5, 13), (6, 7), (6, 12), (7, 8), (7, 12), (7, 18), (8, 9), (8, 18), (9, 10), (9, 17), (9, 18), (10, 11), (10, 17), (11, 17), (11, 19), (12, 13), (12, 18), (13, 15), (13, 18), (13, 21), (14, 16), (14, 17), (14, 19), (14, 20), (15, 16), (15, 18), (15, 20), (15, 21), (16, 17), (16, 18), (16, 20), (17, 18), (17, 19), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 39], [[4, 5, 39]]⟩,
  ⟨[(0, 2)], 2, [30, 38], [[38, 39, 49], [30, 31, 49]]⟩,
  ⟨[], 1, [37, 45], [[37, 38, 45]]⟩,
  ⟨[(3, 4)], 1, [40, 47], [[37, 40, 47]]⟩,
  ⟨[(4, 5)], 1, [7, 8], [[7, 8, 40]]⟩,
  ⟨[(4, 6)], 1, [41, 43], [[41, 43, 47]]⟩,
  ⟨[(4, 6)], 2, [9, 44], [[43, 44, 50], [8, 9, 50]]⟩,
  ⟨[(3, 6), (4, 7)], 2, [42, 48], [[45, 46, 48], [41, 42, 46]]⟩,
  ⟨[(4, 7)], 2, [35, 36], [[34, 36, 44], [34, 35, 42]]⟩,
  ⟨[(0, 6), (5, 7)], 2, [3], [[3, 4, 7]]⟩,
  ⟨[(2, 6)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[(4, 6)], 2, [25, 27], [[26, 27, 48], [25, 26, 29]]⟩,
  ⟨[(5, 7)], 1, [13, 14], [[13, 14, 36]]⟩,
  ⟨[(3, 7)], 2, [6, 10], [[10, 11, 14], [6, 9, 11]]⟩,
  ⟨[(0, 8)], 1, [32, 33], [[32, 33, 35]]⟩,
  ⟨[(3, 9)], 2, [12, 16], [[16, 17, 32], [12, 13, 17]]⟩,
  ⟨[(5, 9)], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[(3, 9)], 2, [20, 21], [[20, 22, 24], [21, 22, 33]]⟩,
  ⟨[(5, 9)], 2, [15, 18], [[18, 19, 21], [15, 16, 19]]⟩,
  ⟨[(0, 1), (1, 2), (2, 7), (3, 7), (4, 8), (5, 9), (6, 10), (7, 9), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[70729, 9289, 17, 17179878473, 137438953489, 76846153, 4494409, 4, 265, 521],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [28], [], [14], [], [], [], [9], [], [], [8, 9], [], [], [6], [], [1], [], [0, 1], [], [], [2], [], [], [2, 4], [], [12], [12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [5, 6], [0, 1, 3], [], [0, 1, 3, 5, 6, 7], [8, 9, 10], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [27, 28], [14, 22], [8, 9, 10, 14, 15, 19, 20, 21, 22, 23], [0, 1, 3, 5, 6, 7, 16], [8, 9, 10, 15, 19, 20], [8, 9, 10, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 3, 5, 6, 7, 8, 9, 10, 14, 15, 16, 18, 19, 20, 21, 22, 23], [14, 22, 23], [2, 4, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28], [20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2045


open D2045
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2045
noncomputable def D1946seed1_0 := weave 18 Bench.D1946.init Bench.D1947.init
noncomputable def D1946seed1_1 := weave 18 Bench.D1953.init Bench.D1955.init
noncomputable def D1946seed1_2 := weave 18 Bench.D1956.init Bench.D1957.init
noncomputable def D1946seed1_3 := weave 18 Bench.D1958.init Bench.D2045.init
noncomputable def D1946seed2_0 := weave 19 D1946seed1_0 D1946seed1_1
noncomputable def D1946seed2_1 := weave 19 D1946seed1_2 D1946seed1_3
noncomputable def D1946seed3_0 := weave 20 D1946seed2_0 D1946seed2_1
theorem D1946v0 : Verified Wide12x3.dims Wide12x3.wires D1946seed3_0 0 D1946seed3_0 := start _ _ _
theorem D1946ck6 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 6 D1946seed3_0 = true := by decide +kernel
theorem D1946v6 : Verified Wide12x3.dims Wide12x3.wires D1946seed3_0 6 (validMask Wide12x3.dims) := chunk_verified (n:=6) Wide12x3.good Wide12x3.perm D1946v0 D1946ck6
theorem D1946split3_0 : Full Wide12x2.dims Wide12x2.wires D1946seed2_0 6 ∧ Full Wide12x2.dims Wide12x2.wires D1946seed2_1 6 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D1946v6
theorem D1946split2_0 : Full Wide12x1.dims Wide12x1.wires D1946seed1_0 6 ∧ Full Wide12x1.dims Wide12x1.wires D1946seed1_1 6 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1946split3_0.1
theorem D1946split2_1 : Full Wide12x1.dims Wide12x1.wires D1946seed1_2 6 ∧ Full Wide12x1.dims Wide12x1.wires D1946seed1_3 6 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1946split3_0.2
theorem D1946split1_0 : Full gs net Bench.D1946.init 6 ∧ Full gs net Bench.D1947.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1946split2_0.1
theorem D1946split1_1 : Full gs net Bench.D1953.init 6 ∧ Full gs net Bench.D1955.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1946split2_0.2
theorem D1946split1_2 : Full gs net Bench.D1956.init 6 ∧ Full gs net Bench.D1957.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1946split2_1.1
theorem D1946split1_3 : Full gs net Bench.D1958.init 6 ∧ Full gs net Bench.D2045.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1946split2_1.2
theorem Bench.D1946.result : Certified Bench.D1946.D1946.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1946.program_ok routing D1946split1_0.1
#print axioms Bench.D1946.result
theorem Bench.D1947.result : Certified Bench.D1947.D1947.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1947.program_ok routing D1946split1_0.2
#print axioms Bench.D1947.result
theorem Bench.D1953.result : Certified Bench.D1953.D1953.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1953.program_ok routing D1946split1_1.1
#print axioms Bench.D1953.result
theorem Bench.D1955.result : Certified Bench.D1955.D1955.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1955.program_ok routing D1946split1_1.2
#print axioms Bench.D1955.result
theorem Bench.D1956.result : Certified Bench.D1956.D1956.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1956.program_ok routing D1946split1_2.1
#print axioms Bench.D1956.result
theorem Bench.D1957.result : Certified Bench.D1957.D1957.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1957.program_ok routing D1946split1_2.2
#print axioms Bench.D1957.result
theorem Bench.D1958.result : Certified Bench.D1958.D1958.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1958.program_ok routing D1946split1_3.1
#print axioms Bench.D1958.result
theorem Bench.D2045.result : Certified Bench.D2045.D2045.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2045.program_ok routing D1946split1_3.2
#print axioms Bench.D2045.result
