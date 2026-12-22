import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D2898
namespace D2898
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 17), (1, 20), (2, 3), (2, 17), (3, 4), (3, 12), (3, 13), (3, 17), (4, 5), (4, 13), (4, 18), (5, 6), (5, 18), (6, 7), (6, 14), (6, 18), (7, 8), (7, 12), (7, 14), (7, 15), (8, 9), (8, 15), (8, 21), (9, 10), (9, 21), (10, 11), (10, 19), (10, 21), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 18), (14, 18), (15, 16), (15, 19), (15, 21), (16, 17), (16, 19), (16, 20), (17, 20), (19, 20), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [21, 22, 35], [[21, 22, 35]]⟩,
  ⟨[], 1, [34, 39], [[34, 35, 39]]⟩,
  ⟨[(1, 3)], 1, [17, 18], [[17, 18, 22]]⟩,
  ⟨[(1, 3)], 2, [19, 40], [[18, 19, 41], [39, 40, 41]]⟩,
  ⟨[(2, 4)], 1, [9, 10], [[9, 10, 34]]⟩,
  ⟨[(2, 4)], 2, [8, 14], [[8, 10, 13], [13, 14, 40]]⟩,
  ⟨[(0, 5)], 1, [23, 36], [[21, 23, 36]]⟩,
  ⟨[(2, 6)], 1, [11, 38], [[9, 11, 38]]⟩,
  ⟨[(2, 6)], 2, [42, 45], [[36, 37, 42], [37, 38, 45]]⟩,
  ⟨[(5, 7)], 1, [20, 25], [[20, 23, 25]]⟩,
  ⟨[], 1, [26, 44], [[25, 26, 44]]⟩,
  ⟨[(6, 8)], 2, [46, 50], [[43, 44, 50], [42, 43, 46]]⟩,
  ⟨[(5, 9)], 2, [48, 49], [[45, 47, 48], [46, 47, 49]]⟩,
  ⟨[(5, 9)], 1, [30, 31], [[30, 31, 50]]⟩,
  ⟨[(6, 9)], 2, [24, 27], [[27, 28, 31], [24, 26, 28]]⟩,
  ⟨[(5, 9), (6, 10)], 2, [29, 33], [[29, 30, 32], [32, 33, 49]]⟩,
  ⟨[], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(8, 9)], 2, [0, 4], [[0, 2, 5], [4, 5, 48]]⟩,
  ⟨[(0, 9), (3, 10)], 2, [12, 15], [[15, 16, 19], [12, 14, 16]]⟩,
  ⟨[(2, 9), (3, 10)], 2, [3, 6], [[3, 4, 7], [6, 7, 11]]⟩,
  ⟨[(1, 9), (2, 10), (3, 4), (4, 10), (5, 10), (6, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 1097, 299337, 8556873, 137438954057, 17, 16713, 1225953609, 4, 68325705],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [4], [], [0], [], [], [], [0, 1], [], [22], [], [], [3], [], [], [2, 3], [], [2, 3, 22, 23, 24, 25, 26, 27, 28, 29], [27], [], [], [17], [], [], [10], [], [], [9, 10], [7], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [24], [2, 3, 22, 23, 24, 25, 26, 28], [2, 3, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [0, 1, 20], [2, 3, 22, 23, 25, 26], [22, 23], [2, 3, 25], [2, 3, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29], [9, 10, 11, 14, 16, 17], [16, 17], [0, 1, 19, 20], [2, 3, 9, 10, 11, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 4, 5, 12, 19, 20], [4, 5], [0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [9, 10, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2898


open D2898
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2898
namespace Bench.D2901
namespace D2901
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (0, 13), (0, 17), (1, 2), (1, 13), (1, 18), (2, 3), (2, 18), (3, 4), (3, 14), (3, 18), (4, 5), (4, 12), (4, 14), (4, 15), (5, 6), (5, 15), (6, 7), (6, 15), (6, 19), (7, 8), (7, 19), (7, 21), (8, 9), (8, 20), (8, 21), (9, 10), (9, 20), (10, 11), (10, 17), (10, 20), (11, 17), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 18), (14, 18), (15, 16), (15, 19), (16, 17), (16, 19), (16, 20), (16, 21), (17, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 33], [[1, 4, 33]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 33]]⟩,
  ⟨[(0, 2)], 1, [2, 38], [[2, 4, 38]]⟩,
  ⟨[], 1, [37, 44], [[37, 38, 44]]⟩,
  ⟨[(0, 3)], 2, [32, 46], [[44, 46, 48], [31, 32, 48]]⟩,
  ⟨[(2, 4)], 1, [3, 34], [[2, 3, 34]]⟩,
  ⟨[(4, 5)], 1, [0, 6], [[0, 3, 6]]⟩,
  ⟨[], 1, [7, 40], [[6, 7, 40]]⟩,
  ⟨[(4, 6)], 2, [35, 41], [[39, 40, 41], [34, 35, 39]]⟩,
  ⟨[(6, 7)], 1, [14, 15], [[14, 15, 35]]⟩,
  ⟨[(0, 8)], 2, [16, 42], [[14, 16, 36], [36, 37, 42]]⟩,
  ⟨[], 1, [43, 45], [[42, 43, 45]]⟩,
  ⟨[(2, 8)], 2, [49, 50], [[46, 47, 50], [45, 47, 49]]⟩,
  ⟨[(0, 8), (6, 9)], 2, [10, 12], [[10, 11, 15], [11, 12, 41]]⟩,
  ⟨[(0, 9)], 1, [23, 24], [[23, 24, 49]]⟩,
  ⟨[(6, 9)], 2, [22, 26], [[22, 24, 27], [26, 27, 50]]⟩,
  ⟨[(2, 9), (6, 10)], 2, [19, 20], [[19, 21, 23], [20, 21, 43]]⟩,
  ⟨[(3, 9), (6, 10)], 2, [25, 28], [[28, 29, 32], [25, 26, 29]]⟩,
  ⟨[(0, 9), (4, 10)], 2, [5, 8], [[5, 7, 9], [8, 9, 12]]⟩,
  ⟨[(6, 9), (7, 10)], 2, [13, 17], [[17, 18, 20], [13, 16, 18]]⟩,
  ⟨[(0, 5), (1, 6), (2, 7), (3, 8), (4, 9), (5, 10), (6, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 2337, 66849, 137438953476, 16, 129, 2237729, 71968033, 17442081],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [22], [], [], [2], [], [], [2, 3], [], [2, 3, 11, 12, 18, 19, 20, 21, 22, 23], [11], [], [], [1], [], [0, 1], [], [], [6], [], [], [], [8], [], [5], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [23], [2, 3, 12, 19, 20, 21, 22, 23], [2, 3, 11, 12, 16, 18, 19, 20, 21, 22, 23], [], [27], [2, 3, 12, 19, 21, 22], [21, 22], [2, 3, 12], [2, 3, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 7], [26, 27], [0, 1, 2, 3, 7, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 2, 3, 6, 7, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27], [6, 10], [8, 9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2901


open D2901
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2901
namespace Bench.D3116
namespace D3116
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 15), (0, 16), (1, 2), (1, 15), (2, 3), (2, 14), (2, 15), (2, 17), (3, 4), (3, 17), (3, 20), (4, 5), (4, 20), (5, 6), (5, 13), (5, 18), (5, 20), (6, 7), (6, 18), (7, 8), (7, 18), (7, 19), (8, 9), (8, 19), (9, 10), (9, 12), (9, 19), (10, 11), (10, 12), (10, 16), (11, 16), (12, 13), (12, 14), (12, 15), (12, 16), (12, 19), (13, 14), (13, 17), (13, 18), (13, 19), (13, 20), (14, 15), (14, 17), (15, 16), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [6, 9, 11], [[6, 9, 11]]⟩,
  ⟨[], 1, [12, 46], [[11, 12, 46]]⟩,
  ⟨[(1, 3)], 1, [7, 44], [[7, 9, 44]]⟩,
  ⟨[(1, 3)], 2, [38, 42], [[39, 42, 46], [38, 39, 44]]⟩,
  ⟨[(3, 4)], 1, [33, 34], [[33, 34, 38]]⟩,
  ⟨[(3, 5)], 1, [16, 18], [[16, 18, 42]]⟩,
  ⟨[(4, 6)], 1, [37, 41], [[33, 37, 41]]⟩,
  ⟨[(5, 6)], 2, [17, 47], [[16, 17, 40], [40, 41, 47]]⟩,
  ⟨[(2, 6), (4, 7)], 2, [10, 13], [[10, 12, 14], [13, 14, 18]]⟩,
  ⟨[(1, 6), (3, 7)], 2, [8, 35], [[7, 8, 43], [34, 35, 43]]⟩,
  ⟨[(6, 7)], 1, [4, 5], [[4, 5, 8]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[(6, 8)], 2, [3, 36], [[35, 36, 45], [2, 3, 45]]⟩,
  ⟨[(8, 9)], 1, [32], [[1, 3, 32]]⟩,
  ⟨[], 2, [29, 30], [[29, 31, 32], [30, 31, 36]]⟩,
  ⟨[(5, 8)], 2, [26, 28], [[27, 28, 37], [26, 27, 30]]⟩,
  ⟨[(4, 9)], 1, [22, 23], [[22, 23, 47]]⟩,
  ⟨[(2, 10)], 2, [15, 19], [[19, 20, 22], [15, 17, 20]]⟩,
  ⟨[(2, 9), (4, 10)], 2, [21, 24], [[24, 25, 28], [21, 23, 25]]⟩,
  ⟨[(0, 6), (1, 7), (2, 6), (3, 7), (4, 7), (5, 6), (6, 7), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[153658449, 74833, 145, 4, 8, 529, 140369, 8954961, 4177],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [12], [], [], [12, 13], [], [], [27], [], [], [16], [], [], [], [16, 17], [], [3], [], [2, 3], [], [], [1], [], [], [0, 1], [], [6], [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 18, 19, 20], [0, 1, 2, 3, 4, 5, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 5], [16, 17, 21, 23, 24, 25, 26, 27], [16, 17, 21, 23, 26, 27], [18], [2, 3, 4, 18, 19], [16, 17, 21], [12, 13, 14], [25], [11], [26, 27], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3116


open D3116
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3116
namespace Bench.D3118
namespace D3118
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (0, 18), (1, 2), (1, 18), (1, 19), (2, 3), (2, 19), (3, 4), (3, 12), (3, 19), (4, 5), (4, 12), (5, 6), (5, 12), (5, 15), (5, 16), (5, 17), (6, 7), (6, 17), (7, 8), (7, 17), (7, 20), (8, 9), (8, 20), (9, 10), (9, 14), (9, 20), (10, 11), (10, 14), (11, 13), (11, 14), (12, 13), (12, 15), (12, 18), (12, 19), (13, 14), (13, 15), (13, 18), (14, 15), (14, 16), (14, 20), (15, 16), (16, 17), (16, 20), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [37, 38, 40], [[37, 38, 40]]⟩,
  ⟨[], 1, [41, 43], [[40, 41, 43]]⟩,
  ⟨[(1, 3)], 1, [33, 34], [[33, 34, 38]]⟩,
  ⟨[(1, 3)], 2, [15, 17], [[16, 17, 43], [15, 16, 34]]⟩,
  ⟨[(3, 4)], 1, [12, 13], [[12, 13, 15]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 13]]⟩,
  ⟨[], 1, [11, 36], [[10, 11, 36]]⟩,
  ⟨[(1, 6)], 2, [39, 47], [[33, 35, 39], [35, 36, 47]]⟩,
  ⟨[(6, 7)], 1, [2, 3], [[2, 3, 39]]⟩,
  ⟨[(7, 8)], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(0, 7)], 2, [32], [[31, 32, 37]]⟩,
  ⟨[(0, 7)], 2, [0, 6], [[5, 6, 47], [0, 3, 5]]⟩,
  ⟨[(1, 6)], 2, [4, 7], [[7, 8, 11], [4, 6, 8]]⟩,
  ⟨[(2, 7)], 1, [42, 45], [[41, 42, 45]]⟩,
  ⟨[(3, 7)], 2, [18, 46], [[44, 45, 46], [17, 18, 44]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 46]]⟩,
  ⟨[(7, 9)], 2, [14, 19], [[19, 20, 22], [14, 18, 20]]⟩,
  ⟨[(7, 9)], 1, [21, 25], [[21, 23, 25]]⟩,
  ⟨[(3, 9)], 2, [24, 27], [[24, 25, 28], [27, 28, 42]]⟩,
  ⟨[(0, 9)], 2, [26, 29], [[26, 27, 30], [29, 30, 32]]⟩,
  ⟨[(0, 1), (1, 6), (3, 5), (5, 8), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1169, 4, 153637521, 70289, 135825, 266897, 8, 65, 8934033],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [14], [], [], [12], [], [], [11, 12], [], [21], [], [21, 22], [], [], [], [], [6], [], [5, 6], [], [], [4], [], [], [2, 4], [], [0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1], [11, 12, 13, 14, 17, 18, 19, 20], [21, 22, 24], [11, 12, 13, 14, 19, 20], [11, 12, 20], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 24, 25], [17], [2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 26], [2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 3, 4], [23], [9], [5, 6, 7, 8, 9], [5, 6, 7], [13, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3118


open D3118
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3118
namespace Bench.D3126
namespace D3126
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 18), (1, 2), (1, 18), (2, 3), (2, 17), (2, 18), (3, 4), (3, 15), (3, 16), (3, 17), (3, 20), (4, 5), (4, 20), (5, 6), (5, 19), (5, 20), (6, 7), (6, 19), (7, 8), (7, 14), (7, 19), (8, 9), (8, 13), (8, 14), (9, 10), (9, 13), (10, 11), (10, 12), (10, 13), (11, 12), (12, 13), (12, 15), (12, 17), (12, 18), (13, 14), (13, 15), (13, 16), (14, 16), (14, 19), (14, 20), (15, 16), (15, 17), (16, 20), (17, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [40, 42, 45], [[40, 42, 45]]⟩,
  ⟨[(0, 2)], 1, [37, 39], [[37, 39, 40]]⟩,
  ⟨[], 1, [38, 43], [[38, 39, 43]]⟩,
  ⟨[(0, 3)], 2, [10, 13], [[11, 13, 45], [10, 11, 43]]⟩,
  ⟨[(3, 4)], 1, [12, 44], [[10, 12, 44]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 44]]⟩,
  ⟨[], 1, [36, 46], [[35, 36, 46]]⟩,
  ⟨[(4, 6)], 2, [6, 8], [[7, 8, 46], [6, 7, 12]]⟩,
  ⟨[(0, 6), (5, 7)], 2, [33], [[33, 34, 38]]⟩,
  ⟨[(4, 6)], 1, [2, 3], [[2, 3, 36]]⟩,
  ⟨[(6, 7)], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(4, 6)], 2, [29, 31], [[30, 31, 33], [29, 30, 32]]⟩,
  ⟨[(4, 6), (5, 7)], 2, [0, 4], [[0, 3, 5], [4, 5, 8]]⟩,
  ⟨[(2, 7)], 1, [25, 26], [[25, 26, 37]]⟩,
  ⟨[(1, 8)], 1, [41, 47], [[41, 42, 47]]⟩,
  ⟨[(1, 9)], 2, [21, 23], [[22, 23, 41], [21, 22, 26]]⟩,
  ⟨[(1, 9)], 1, [17, 18], [[17, 18, 47]]⟩,
  ⟨[(3, 9)], 2, [9, 14], [[14, 15, 18], [9, 13, 15]]⟩,
  ⟨[(5, 9), (7, 10)], 2, [24, 27], [[27, 28, 31], [24, 25, 28]]⟩,
  ⟨[(1, 9), (3, 10)], 2, [16, 19], [[16, 17, 20], [19, 20, 23]]⟩,
  ⟨[(0, 6), (1, 2), (2, 6), (3, 5), (4, 7), (5, 9), (6, 10), (7, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 36258385, 4801105, 1105, 2129, 145, 8, 148049, 8273],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [11], [], [], [11, 12], [], [], [], [19], [], [], [5], [], [], [4, 5], [], [0], [], [], [0, 1], [], [], [8], [], [3], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [11, 12, 16, 18, 19, 20, 21, 22], [11, 12, 16, 18, 20], [16], [8, 10], [0, 1, 4, 5, 6, 7, 8, 9, 10, 23, 24, 25, 26, 27], [0, 1, 4, 5, 6, 7, 8, 9, 10, 23, 26, 27], [0, 1, 4, 5, 6, 7, 9, 23, 27], [0, 1, 7], [0, 1, 4, 5, 6, 7, 9], [24], [19, 22], [23], [11, 12, 18], [4, 5, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3126


open D3126
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3126
namespace Bench.D3127
namespace D3127
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (0, 14), (0, 20), (1, 2), (1, 14), (2, 3), (2, 14), (2, 19), (3, 4), (3, 19), (4, 5), (4, 18), (4, 19), (5, 6), (5, 15), (5, 16), (5, 18), (6, 7), (6, 16), (7, 8), (7, 16), (7, 17), (8, 9), (8, 17), (9, 10), (9, 12), (9, 17), (10, 11), (10, 12), (10, 20), (11, 20), (12, 13), (12, 15), (12, 16), (12, 17), (12, 20), (13, 14), (13, 15), (13, 18), (13, 19), (13, 20), (14, 19), (15, 16), (15, 18), (16, 17), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 4, 42], [[2, 4, 42]]⟩,
  ⟨[(0, 2)], 1, [3, 38], [[2, 3, 38]]⟩,
  ⟨[], 1, [41, 43], [[38, 41, 43]]⟩,
  ⟨[(0, 4)], 1, [33, 37], [[33, 37, 42]]⟩,
  ⟨[(3, 5)], 1, [40, 47], [[40, 41, 47]]⟩,
  ⟨[(4, 6)], 2, [34, 45], [[33, 34, 39], [39, 40, 45]]⟩,
  ⟨[], 1, [16, 18], [[16, 18, 45]]⟩,
  ⟨[(5, 7)], 2, [17, 35], [[16, 17, 44], [34, 35, 44]]⟩,
  ⟨[(1, 7)], 1, [32], [[1, 4, 32]]⟩,
  ⟨[(3, 6)], 2, [29, 30], [[29, 31, 32], [30, 31, 37]]⟩,
  ⟨[(4, 7)], 1, [13, 14], [[13, 14, 47]]⟩,
  ⟨[], 1, [10, 11], [[10, 11, 14]]⟩,
  ⟨[(0, 8)], 2, [7, 8], [[7, 9, 11], [8, 9, 43]]⟩,
  ⟨[(5, 8), (7, 9)], 2, [12], [[12, 13, 18]]⟩,
  ⟨[(2, 8)], 2, [0, 5], [[5, 6, 8], [0, 3, 6]]⟩,
  ⟨[(1, 8)], 1, [36, 46], [[35, 36, 46]]⟩,
  ⟨[(4, 9)], 2, [26, 28], [[26, 27, 30], [27, 28, 36]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 28]]⟩,
  ⟨[(4, 9)], 2, [21, 22], [[21, 23, 25], [22, 23, 46]]⟩,
  ⟨[(3, 9)], 2, [15, 19], [[15, 17, 20], [19, 20, 22]]⟩,
  ⟨[(0, 7), (2, 5), (3, 7), (4, 5), (5, 9), (6, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[153654433, 4, 8, 70817, 136353, 8950945, 9377, 545, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [9], [], [8, 9], [], [], [11], [], [], [11, 13], [], [], [], [10], [], [0], [], [0, 1], [], [], [2], [], [], [2, 4], [], [5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 25, 26], [0, 1, 2, 3, 4, 6, 7, 18, 19], [0, 1, 2, 3, 4, 6, 7], [2, 4, 6], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [26], [8, 9, 10, 11, 12, 13, 14, 20, 22, 23, 25, 26], [8, 9, 11, 12, 13, 14, 23, 25, 26], [8, 9, 12, 25, 26], [27], [8, 9, 12], [18], [10, 20], [0, 1, 3], [11, 13, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3127


open D3127
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3127
namespace Bench.D3136
namespace D3136
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 14), (1, 15), (1, 19), (2, 3), (2, 14), (3, 4), (3, 13), (3, 14), (3, 20), (4, 5), (4, 20), (5, 6), (5, 18), (5, 20), (6, 7), (6, 18), (7, 8), (7, 17), (7, 18), (8, 9), (8, 17), (9, 10), (9, 12), (9, 16), (9, 17), (10, 11), (10, 16), (11, 16), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 18), (13, 20), (14, 15), (15, 16), (15, 19), (16, 19), (17, 18), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [5, 6, 44], [[5, 6, 44]]⟩,
  ⟨[(0, 2)], 1, [4, 42], [[4, 5, 42]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 42]]⟩,
  ⟨[(0, 3)], 2, [36, 45], [[43, 44, 45], [35, 36, 43]]⟩,
  ⟨[(1, 4)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(1, 4)], 2, [31], [[31, 32, 45]]⟩,
  ⟨[(2, 4)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(0, 5)], 1, [33, 39], [[33, 34, 39]]⟩,
  ⟨[(0, 5)], 2, [7, 10], [[10, 11, 39], [7, 8, 11]]⟩,
  ⟨[(0, 6)], 1, [38, 40], [[33, 38, 40]]⟩,
  ⟨[(6, 7)], 1, [37, 46], [[37, 38, 46]]⟩,
  ⟨[(3, 8)], 2, [27, 28], [[26, 27, 36], [26, 28, 37]]⟩,
  ⟨[(3, 8)], 1, [21, 22], [[21, 22, 46]]⟩,
  ⟨[(3, 9)], 2, [20, 23], [[23, 24, 28], [20, 21, 24]]⟩,
  ⟨[(2, 8), (7, 9)], 2, [25, 29], [[25, 27, 30], [29, 30, 31]]⟩,
  ⟨[(0, 8), (6, 9)], 2, [12, 47], [[40, 41, 47], [10, 12, 41]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 47]]⟩,
  ⟨[(8, 9)], 2, [9, 13], [[13, 14, 17], [9, 12, 14]]⟩,
  ⟨[(3, 9), (8, 10)], 2, [15, 18], [[15, 16, 19], [18, 19, 22]]⟩,
  ⟨[(0, 1), (1, 4), (2, 5), (4, 8), (5, 9), (6, 10), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[76849801, 1161, 17, 33, 143958665, 2400905, 74377, 4, 4233],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [22], [], [19], [], [], [17, 19], [], [], [3], [], [], [2, 3], [], [0], [], [], [0, 1], [], [10], [], [], [], [9, 10], [], [7], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 25, 26], [12], [9, 10, 13], [0, 1, 9, 10, 11, 13, 14], [16, 17, 19], [2, 3, 4, 5, 6], [6], [26], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 25, 26], [22, 27], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27], [0, 1, 11], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3136


open D3136
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3136
namespace Bench.D3151
namespace D3151
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 13), (1, 14), (1, 20), (2, 3), (2, 14), (2, 18), (3, 4), (3, 18), (3, 19), (4, 5), (4, 19), (5, 6), (5, 12), (5, 15), (5, 19), (6, 7), (6, 12), (6, 16), (7, 8), (7, 16), (8, 9), (8, 16), (8, 17), (9, 10), (9, 17), (9, 21), (10, 11), (10, 21), (11, 20), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 17), (13, 20), (14, 15), (14, 18), (15, 18), (15, 19), (16, 17), (17, 20), (17, 21), (18, 19), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [11, 12, 49], [[11, 12, 49]]⟩,
  ⟨[], 1, [44, 45], [[44, 45, 49]]⟩,
  ⟨[(0, 3)], 1, [7, 9], [[7, 9, 11]]⟩,
  ⟨[(2, 3)], 2, [8, 42], [[42, 43, 44], [8, 9, 43]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 42]]⟩,
  ⟨[(4, 5)], 1, [34, 39], [[34, 35, 39]]⟩,
  ⟨[(3, 5)], 2, [3, 4], [[4, 5, 39], [3, 5, 8]]⟩,
  ⟨[(0, 5), (4, 6)], 2, [16, 18], [[16, 17, 36], [17, 18, 45]]⟩,
  ⟨[(4, 6)], 1, [6, 41], [[4, 6, 41]]⟩,
  ⟨[(3, 6)], 2, [38, 47], [[34, 38, 40], [40, 41, 47]]⟩,
  ⟨[(3, 7)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(3, 7)], 2, [33, 48], [[32, 33, 50], [47, 48, 50]]⟩,
  ⟨[(1, 7), (4, 8)], 2, [10, 13], [[10, 12, 14], [13, 14, 18]]⟩,
  ⟨[(6, 8)], 1, [37, 46], [[37, 38, 46]]⟩,
  ⟨[(5, 9)], 2, [15, 21], [[15, 16, 20], [20, 21, 37]]⟩,
  ⟨[], 1, [19, 23], [[19, 21, 23]]⟩,
  ⟨[(5, 9)], 2, [22, 26], [[22, 23, 25], [25, 26, 46]]⟩,
  ⟨[(4, 9)], 2, [24, 29], [[24, 26, 28], [28, 29, 48]]⟩,
  ⟨[(1, 9)], 2, [27, 30], [[27, 29, 31], [30, 31, 33]]⟩,
  ⟨[(0, 3), (1, 3), (3, 7), (4, 6), (5, 8), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[74889, 17, 33, 140425, 2139273, 71869577, 521, 4233, 4, 558408841],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [15], [], [22], [], [], [27], [], [], [10], [], [], [], [10, 11], [], [7], [], [], [6], [], [4, 6], [], [], [2], [], [], [0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1], [10, 11, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [10, 11, 19, 20, 22, 24, 25, 26, 27, 28, 29], [19], [7, 8], [4, 5, 6, 7, 8, 9], [21], [4, 5, 6, 7, 8, 9, 10, 11, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [15, 18], [10, 11, 20, 22, 25, 26, 27, 28, 29], [22, 26], [10, 11, 20, 27, 28, 29], [10, 11, 20], [4, 5, 6], [4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3], [27, 29], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3151


open D3151
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3151
noncomputable def D2898seed1_0 := weave 18 Bench.D2898.init Bench.D2901.init
noncomputable def D2898seed1_1 := weave 18 Bench.D3116.init Bench.D3118.init
noncomputable def D2898seed1_2 := weave 18 Bench.D3126.init Bench.D3127.init
noncomputable def D2898seed1_3 := weave 18 Bench.D3136.init Bench.D3151.init
noncomputable def D2898seed2_0 := weave 19 D2898seed1_0 D2898seed1_1
noncomputable def D2898seed2_1 := weave 19 D2898seed1_2 D2898seed1_3
noncomputable def D2898seed3_0 := weave 20 D2898seed2_0 D2898seed2_1
theorem D2898v0 : Verified Wide12x3.dims Wide12x3.wires D2898seed3_0 0 D2898seed3_0 := start _ _ _
theorem D2898ck7 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 7 D2898seed3_0 = true := by decide +kernel
theorem D2898v7 : Verified Wide12x3.dims Wide12x3.wires D2898seed3_0 7 (validMask Wide12x3.dims) := chunk_verified (n:=7) Wide12x3.good Wide12x3.perm D2898v0 D2898ck7
theorem D2898split3_0 : Full Wide12x2.dims Wide12x2.wires D2898seed2_0 7 ∧ Full Wide12x2.dims Wide12x2.wires D2898seed2_1 7 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D2898v7
theorem D2898split2_0 : Full Wide12x1.dims Wide12x1.wires D2898seed1_0 7 ∧ Full Wide12x1.dims Wide12x1.wires D2898seed1_1 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2898split3_0.1
theorem D2898split2_1 : Full Wide12x1.dims Wide12x1.wires D2898seed1_2 7 ∧ Full Wide12x1.dims Wide12x1.wires D2898seed1_3 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2898split3_0.2
theorem D2898split1_0 : Full gs net Bench.D2898.init 7 ∧ Full gs net Bench.D2901.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2898split2_0.1
theorem D2898split1_1 : Full gs net Bench.D3116.init 7 ∧ Full gs net Bench.D3118.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2898split2_0.2
theorem D2898split1_2 : Full gs net Bench.D3126.init 7 ∧ Full gs net Bench.D3127.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2898split2_1.1
theorem D2898split1_3 : Full gs net Bench.D3136.init 7 ∧ Full gs net Bench.D3151.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2898split2_1.2
theorem Bench.D2898.result : Certified Bench.D2898.D2898.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2898.program_ok routing D2898split1_0.1
#print axioms Bench.D2898.result
theorem Bench.D2901.result : Certified Bench.D2901.D2901.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2901.program_ok routing D2898split1_0.2
#print axioms Bench.D2901.result
theorem Bench.D3116.result : Certified Bench.D3116.D3116.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3116.program_ok routing D2898split1_1.1
#print axioms Bench.D3116.result
theorem Bench.D3118.result : Certified Bench.D3118.D3118.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3118.program_ok routing D2898split1_1.2
#print axioms Bench.D3118.result
theorem Bench.D3126.result : Certified Bench.D3126.D3126.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3126.program_ok routing D2898split1_2.1
#print axioms Bench.D3126.result
theorem Bench.D3127.result : Certified Bench.D3127.D3127.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3127.program_ok routing D2898split1_2.2
#print axioms Bench.D3127.result
theorem Bench.D3136.result : Certified Bench.D3136.D3136.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3136.program_ok routing D2898split1_3.1
#print axioms Bench.D3136.result
theorem Bench.D3151.result : Certified Bench.D3151.D3151.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3151.program_ok routing D2898split1_3.2
#print axioms Bench.D3151.result
