import Wide12x2
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D7313
namespace D7313
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (1, 2), (1, 12), (1, 13), (2, 3), (2, 13), (3, 4), (3, 13), (3, 14), (3, 19), (4, 5), (4, 19), (4, 20), (5, 6), (5, 20), (6, 7), (6, 16), (6, 20), (7, 8), (7, 16), (7, 17), (8, 9), (8, 17), (8, 21), (9, 10), (9, 21), (10, 11), (10, 18), (10, 21), (11, 12), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (14, 19), (15, 16), (15, 19), (15, 20), (16, 17), (16, 20), (17, 18), (17, 21), (18, 21), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [6, 7, 9], [[6, 7, 9]]⟩,
  ⟨[(1, 2)], 1, [3, 5], [[3, 5, 7]]⟩,
  ⟨[], 1, [4, 33], [[4, 5, 33]]⟩,
  ⟨[(1, 3)], 2, [10, 34], [[33, 34, 39], [9, 10, 39]]⟩,
  ⟨[(3, 4)], 1, [11, 41], [[10, 11, 41]]⟩,
  ⟨[(3, 4)], 2, [35, 43], [[40, 41, 43], [34, 35, 40]]⟩,
  ⟨[(1, 5)], 1, [0, 2], [[0, 2, 4]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[], 1, [32, 38], [[31, 32, 38]]⟩,
  ⟨[], 1, [37, 47], [[37, 38, 47]]⟩,
  ⟨[(4, 8)], 2, [42, 45], [[35, 36, 42], [36, 37, 45]]⟩,
  ⟨[(6, 8)], 1, [28, 29], [[28, 29, 32]]⟩,
  ⟨[(4, 8)], 2, [30, 48], [[29, 30, 49], [47, 48, 49]]⟩,
  ⟨[(1, 8), (7, 9)], 2, [46, 50], [[43, 44, 50], [42, 44, 46]]⟩,
  ⟨[(3, 8)], 2, [8, 14], [[8, 11, 13], [13, 14, 50]]⟩,
  ⟨[(6, 9)], 1, [21, 22], [[21, 22, 45]]⟩,
  ⟨[(7, 9)], 2, [20, 25], [[20, 22, 24], [24, 25, 48]]⟩,
  ⟨[(3, 9), (7, 10)], 2, [17, 19], [[18, 19, 46], [17, 18, 21]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [23, 26], [[23, 25, 27], [26, 27, 30]]⟩,
  ⟨[(6, 9), (7, 10)], 2, [12, 15], [[15, 16, 19], [12, 14, 16]]⟩,
  ⟨[(0, 5), (1, 2), (2, 5), (3, 8), (4, 9), (5, 10), (6, 10), (7, 8), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 33, 1097, 34359738372, 299337, 4362569, 613585225, 2121, 16713, 34771273],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [21], [], [], [28], [], [28, 29], [], [], [], [9], [], [], [1], [], [], [0, 1], [], [5], [], [], [6], [], [], [2], [], [], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29], [15], [21, 27], [21, 25, 26, 27, 28, 29], [], [0, 1, 4, 9, 10, 11, 12, 16, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 4, 5, 8, 9, 10, 11, 12, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29], [26, 28, 29], [21, 23, 25, 26, 27, 28, 29], [24], [0, 1, 4, 9, 10, 11, 12, 21, 22, 23, 24, 25, 26, 27, 28, 29], [21, 22, 23, 24, 25, 26, 27, 28, 29], [9, 10, 11, 21, 22, 23, 24, 25, 26, 27, 28, 29], [5, 8], [0, 1, 4], [2, 3, 6, 7, 13, 14], [6, 7], [2, 3, 13], [9, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7313


open D7313
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7313
namespace Bench.D8027
namespace D8027
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 14), (0, 18), (1, 2), (1, 14), (1, 15), (2, 3), (2, 15), (2, 19), (3, 4), (3, 19), (4, 5), (4, 19), (4, 20), (5, 6), (5, 20), (6, 7), (6, 12), (6, 20), (7, 8), (7, 12), (7, 13), (8, 9), (8, 13), (9, 10), (9, 13), (9, 17), (10, 11), (10, 16), (10, 17), (11, 16), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (12, 20), (13, 17), (14, 15), (14, 18), (15, 19), (16, 17), (16, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 32], [[1, 3, 32]]⟩,
  ⟨[(0, 1)], 1, [2, 43], [[2, 3, 43]]⟩,
  ⟨[], 1, [34, 38], [[34, 38, 43]]⟩,
  ⟨[(0, 2)], 2, [31, 36], [[36, 38, 46], [31, 32, 46]]⟩,
  ⟨[(2, 3)], 1, [28, 29], [[28, 29, 31]]⟩,
  ⟨[(2, 3)], 2, [30, 37], [[29, 30, 45], [36, 37, 45]]⟩,
  ⟨[(0, 4)], 1, [35, 42], [[34, 35, 42]]⟩,
  ⟨[(1, 4)], 2, [0, 6], [[5, 6, 42], [0, 2, 5]]⟩,
  ⟨[(0, 5)], 1, [33, 41], [[33, 37, 41]]⟩,
  ⟨[(5, 6)], 1, [21, 22], [[21, 22, 33]]⟩,
  ⟨[(5, 7)], 1, [26, 27], [[26, 27, 41]]⟩,
  ⟨[(5, 8)], 2, [20, 23], [[20, 22, 24], [23, 24, 26]]⟩,
  ⟨[(3, 7), (5, 8)], 2, [25], [[25, 27, 30]]⟩,
  ⟨[(1, 7)], 1, [39, 44], [[35, 39, 44]]⟩,
  ⟨[(0, 7)], 2, [4, 9], [[8, 9, 44], [4, 6, 8]]⟩,
  ⟨[(0, 8)], 1, [40, 47], [[39, 40, 47]]⟩,
  ⟨[(6, 9)], 2, [17, 19], [[18, 19, 40], [17, 18, 21]]⟩,
  ⟨[(0, 9)], 1, [7, 11], [[7, 9, 11]]⟩,
  ⟨[(6, 9)], 2, [10, 14], [[13, 14, 47], [10, 11, 13]]⟩,
  ⟨[(0, 9)], 2, [12, 15], [[15, 16, 19], [12, 14, 16]]⟩,
  ⟨[(0, 4), (1, 7), (2, 6), (3, 4), (4, 9), (5, 10), (6, 8), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[300177, 4363409, 4, 65, 580031633, 143824017, 8, 529, 17553],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [18], [], [], [9], [], [], [4], [], [3, 4], [], [], [1], [], [], [0, 1], [], [6], [], [], [12], [], [12, 13], [], [], [], [11], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [6, 15], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 17, 18, 19], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10], [6, 11, 12, 13, 14, 15, 16, 20, 21], [6, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 17, 18, 19, 25, 26], [0, 1, 2, 3, 4, 5, 7], [0, 1, 5], [12, 13, 14], [17, 18], [26], [8, 9], [11, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D8027


open D8027
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D8027
namespace Bench.D8029
namespace D8029
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 16), (0, 17), (0, 21), (1, 2), (1, 15), (1, 16), (2, 3), (2, 14), (2, 15), (2, 20), (3, 4), (3, 20), (4, 5), (4, 19), (4, 20), (5, 6), (5, 13), (5, 19), (6, 7), (6, 13), (7, 8), (7, 12), (7, 13), (8, 9), (8, 12), (9, 10), (9, 12), (9, 18), (10, 11), (10, 18), (10, 21), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 19), (14, 15), (14, 19), (14, 20), (15, 16), (16, 17), (17, 18), (17, 21), (18, 21), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 33], [[1, 4, 33]]⟩,
  ⟨[(0, 1)], 1, [3, 48], [[3, 4, 48]]⟩,
  ⟨[], 1, [47, 49], [[47, 48, 49]]⟩,
  ⟨[(0, 2)], 2, [30, 31], [[31, 32, 49], [30, 32, 33]]⟩,
  ⟨[], 1, [27, 29], [[27, 29, 31]]⟩,
  ⟨[(0, 3)], 2, [28, 38], [[28, 29, 39], [38, 39, 47]]⟩,
  ⟨[(1, 3)], 2, [2, 37], [[2, 3, 46], [37, 38, 46]]⟩,
  ⟨[], 1, [36, 45], [[36, 37, 45]]⟩,
  ⟨[(3, 4)], 2, [0, 6], [[6, 7, 45], [0, 2, 7]]⟩,
  ⟨[(3, 5)], 1, [35, 42], [[35, 36, 42]]⟩,
  ⟨[(3, 5)], 2, [5, 9], [[9, 10, 42], [5, 6, 10]]⟩,
  ⟨[], 1, [11, 44], [[9, 11, 44]]⟩,
  ⟨[(3, 6)], 2, [40, 50], [[43, 44, 50], [35, 40, 43]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 50]]⟩,
  ⟨[(7, 8)], 1, [14, 19], [[14, 15, 19]]⟩,
  ⟨[(6, 8)], 2, [18, 34], [[18, 19, 41], [34, 40, 41]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 34]]⟩,
  ⟨[(1, 10)], 2, [22, 25], [[22, 23, 26], [25, 26, 28]]⟩,
  ⟨[(3, 9), (7, 10)], 2, [8, 12], [[8, 11, 13], [12, 13, 16]]⟩,
  ⟨[(1, 9), (8, 10)], 2, [17, 20], [[20, 21, 24], [17, 18, 21]]⟩,
  ⟨[(0, 4), (1, 5), (2, 5), (3, 8), (4, 6), (5, 9), (6, 10), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9589025, 282913, 545, 65, 4, 8, 575820065, 37153, 2081, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [], [18], [], [], [15], [], [], [2], [], [], [2, 3], [], [], [9], [], [1], [], [], [0, 1], [], [4], [], [4, 5], [], [], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [0, 1, 6], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [4, 5, 22], [0, 1, 6, 7, 8, 9], [7, 9], [14, 15], [2, 3, 10, 11, 13], [13], [17, 18], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28], [2, 3, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D8029


open D8029
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D8029
namespace Bench.D8040
namespace D8040
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (0, 18), (1, 2), (1, 12), (2, 3), (2, 12), (2, 19), (3, 4), (3, 19), (4, 5), (4, 19), (4, 21), (5, 6), (5, 21), (6, 7), (6, 20), (6, 21), (7, 8), (7, 14), (7, 15), (7, 20), (8, 9), (8, 15), (8, 16), (9, 10), (9, 16), (9, 17), (10, 11), (10, 17), (10, 18), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (13, 19), (13, 20), (13, 21), (14, 15), (14, 20), (15, 16), (16, 17), (17, 18), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 36, 46], [[35, 36, 46]]⟩,
  ⟨[(0, 2)], 1, [34, 44], [[34, 35, 44]]⟩,
  ⟨[(0, 3)], 1, [24, 25], [[24, 25, 46]]⟩,
  ⟨[(0, 4)], 2, [19, 20], [[20, 21, 44], [19, 21, 24]]⟩,
  ⟨[(1, 4)], 1, [37, 47], [[36, 37, 47]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 47]]⟩,
  ⟨[], 1, [26, 30], [[26, 28, 30]]⟩,
  ⟨[(4, 6)], 2, [31, 38], [[30, 31, 48], [37, 38, 48]]⟩,
  ⟨[], 1, [2, 3], [[2, 3, 38]]⟩,
  ⟨[], 1, [32], [[1, 3, 32]]⟩,
  ⟨[(6, 7)], 2, [29], [[29, 31, 32]]⟩,
  ⟨[(2, 7)], 1, [33, 40], [[33, 34, 40]]⟩,
  ⟨[(1, 7)], 2, [22, 42], [[20, 22, 45], [40, 42, 45]]⟩,
  ⟨[(0, 7), (5, 8)], 2, [23], [[23, 25, 27]]⟩,
  ⟨[(0, 7)], 1, [16, 17], [[16, 17, 22]]⟩,
  ⟨[(5, 7)], 2, [18, 43], [[17, 18, 50], [42, 43, 50]]⟩,
  ⟨[(1, 7)], 2, [39, 49], [[33, 39, 41], [41, 43, 49]]⟩,
  ⟨[(6, 8)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(7, 8)], 2, [4, 8], [[4, 5, 7], [7, 8, 39]]⟩,
  ⟨[(1, 9)], 1, [14, 15], [[14, 15, 18]]⟩,
  ⟨[(6, 9)], 2, [11, 12], [[11, 13, 15], [12, 13, 49]]⟩,
  ⟨[(1, 9)], 2, [6, 9], [[6, 8, 10], [9, 10, 12]]⟩,
  ⟨[(0, 7), (1, 8), (2, 9), (3, 10), (4, 8), (5, 6), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8589934596, 1133137, 2181713, 34163281, 277432913, 8, 273, 150097, 8785],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [7], [], [5, 7], [], [], [0], [], [0, 1], [], [], [2], [], [], [2, 4], [], [], [], [12], [], [26], [], [], [13], [], [], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 25, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 23, 24, 25, 26, 27, 28, 29], [19], [5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15], [5, 6, 7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 3, 5, 6, 7, 8, 9], [25], [12, 14], [26, 27], [13, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 23, 24, 25, 26, 27, 28, 29], [0, 1, 3], [2, 4, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D8040


open D8040
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D8040
noncomputable def D7313seed1_0 := weave 18 Bench.D7313.init Bench.D8027.init
noncomputable def D7313seed1_1 := weave 18 Bench.D8029.init Bench.D8040.init
noncomputable def D7313seed2_0 := weave 19 D7313seed1_0 D7313seed1_1
theorem D7313v0 : Verified Wide12x2.dims Wide12x2.wires D7313seed2_0 0 D7313seed2_0 := start _ _ _
theorem D7313ck7 : checkChunk Wide12x2.dims Wide12x2.wires (validMask Wide12x2.dims) 7 D7313seed2_0 = true := by decide +kernel
theorem D7313v7 : Verified Wide12x2.dims Wide12x2.wires D7313seed2_0 7 (validMask Wide12x2.dims) := chunk_verified (n:=7) Wide12x2.good Wide12x2.perm D7313v0 D7313ck7
theorem D7313split2_0 : Full Wide12x1.dims Wide12x1.wires D7313seed1_0 7 ∧ Full Wide12x1.dims Wide12x1.wires D7313seed1_1 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D7313v7
theorem D7313split1_0 : Full gs net Bench.D7313.init 7 ∧ Full gs net Bench.D8027.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D7313split2_0.1
theorem D7313split1_1 : Full gs net Bench.D8029.init 7 ∧ Full gs net Bench.D8040.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D7313split2_0.2
theorem Bench.D7313.result : Certified Bench.D7313.D7313.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7313.program_ok routing D7313split1_0.1
#print axioms Bench.D7313.result
theorem Bench.D8027.result : Certified Bench.D8027.D8027.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D8027.program_ok routing D7313split1_0.2
#print axioms Bench.D8027.result
theorem Bench.D8029.result : Certified Bench.D8029.D8029.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D8029.program_ok routing D7313split1_1.1
#print axioms Bench.D8029.result
theorem Bench.D8040.result : Certified Bench.D8040.D8040.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D8040.program_ok routing D7313split1_1.2
#print axioms Bench.D8040.result
