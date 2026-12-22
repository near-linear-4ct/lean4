import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D3190
namespace D3190
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 16), (0, 18), (1, 2), (1, 18), (2, 3), (2, 13), (2, 18), (3, 4), (3, 13), (4, 5), (4, 12), (4, 13), (5, 6), (5, 12), (6, 7), (6, 12), (6, 17), (7, 8), (7, 17), (8, 9), (8, 15), (8, 17), (9, 10), (9, 15), (9, 19), (10, 11), (10, 19), (10, 20), (11, 16), (11, 20), (12, 13), (12, 14), (12, 15), (12, 17), (13, 14), (13, 16), (13, 18), (14, 15), (14, 16), (14, 19), (14, 20), (15, 17), (15, 19), (16, 18), (16, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [28, 29, 47], [[28, 29, 47]]⟩,
  ⟨[], 1, [41, 42], [[41, 42, 47]]⟩,
  ⟨[(0, 3)], 1, [24, 26], [[24, 26, 28]]⟩,
  ⟨[(2, 3)], 2, [25, 39], [[25, 26, 44], [39, 41, 44]]⟩,
  ⟨[(0, 4)], 1, [40, 46], [[40, 42, 46]]⟩,
  ⟨[(4, 5)], 1, [36, 37], [[36, 37, 40]]⟩,
  ⟨[(0, 6)], 2, [32, 34], [[32, 33, 36], [33, 34, 39]]⟩,
  ⟨[(3, 6)], 1, [21, 22], [[21, 22, 25]]⟩,
  ⟨[(3, 6)], 2, [23, 35], [[22, 23, 43], [34, 35, 43]]⟩,
  ⟨[(1, 6), (4, 7)], 2, [27, 30], [[30, 31, 46], [27, 29, 31]]⟩,
  ⟨[], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(0, 6)], 2, [3, 38], [[37, 38, 45], [2, 3, 45]]⟩,
  ⟨[(6, 7)], 1, [0, 5], [[0, 3, 5]]⟩,
  ⟨[(6, 7)], 2, [4, 7], [[4, 5, 8], [7, 8, 38]]⟩,
  ⟨[(5, 8)], 1, [12, 13], [[12, 13, 32]]⟩,
  ⟨[(5, 8)], 2, [6, 9], [[9, 10, 13], [6, 7, 10]]⟩,
  ⟨[(4, 9)], 1, [17, 18], [[17, 18, 35]]⟩,
  ⟨[(5, 10)], 2, [11, 14], [[11, 12, 15], [14, 15, 17]]⟩,
  ⟨[(1, 9), (5, 10)], 2, [16, 19], [[19, 20, 23], [16, 18, 20]]⟩,
  ⟨[(0, 6), (1, 7), (2, 8), (3, 4), (4, 7), (6, 9), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4689, 145, 8589939281, 4803153, 4, 281169, 8, 69814865, 556354129],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [10], [], [], [8, 10], [], [6], [], [], [5, 6], [], [2], [], [2, 3], [], [], [1], [], [], [0, 1], [], [18], [], [], [25], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [15], [5, 6, 7], [], [0, 1, 2, 3, 4, 16, 17], [2, 3, 4], [5, 6, 7, 19], [8, 9, 10, 11, 12], [8, 9, 10], [0, 1, 2, 3, 4, 16, 17, 20], [5, 6, 7, 8, 9, 10, 11, 12, 19, 21], [0, 1, 2, 3, 4, 16, 17, 18, 20, 23, 24], [0, 1, 2, 3, 4, 16, 17, 18, 20, 23, 24, 25, 26, 27], [0, 1, 16], [18, 23], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [25, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3190


open D3190
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3190
namespace Bench.D3245
namespace D3245
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (0, 21), (1, 2), (1, 21), (2, 3), (2, 14), (2, 15), (2, 21), (3, 4), (3, 15), (3, 17), (4, 5), (4, 17), (5, 6), (5, 16), (5, 17), (6, 7), (6, 13), (6, 16), (7, 8), (7, 13), (8, 9), (8, 12), (8, 13), (9, 10), (9, 12), (10, 11), (10, 12), (10, 19), (11, 19), (11, 20), (12, 13), (12, 14), (12, 18), (12, 19), (13, 14), (13, 15), (13, 16), (14, 15), (14, 18), (14, 21), (15, 16), (15, 17), (16, 17), (18, 19), (18, 20), (18, 21), (19, 20), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[(0, 1)], 1, [3, 50], [[2, 3, 50]]⟩,
  ⟨[(0, 2)], 1, [31, 49], [[31, 32, 49]]⟩,
  ⟨[(0, 2)], 2, [46, 48], [[46, 47, 49], [47, 48, 50]]⟩,
  ⟨[(2, 3)], 1, [35, 36], [[35, 36, 46]]⟩,
  ⟨[(2, 4)], 2, [34, 42], [[34, 35, 41], [41, 42, 48]]⟩,
  ⟨[(1, 4)], 1, [0, 5], [[0, 3, 5]]⟩,
  ⟨[(1, 4)], 2, [4, 7], [[7, 9, 42], [4, 5, 9]]⟩,
  ⟨[(0, 4), (2, 5)], 2, [28, 29], [[29, 30, 36], [28, 30, 31]]⟩,
  ⟨[(3, 5)], 1, [33, 37], [[33, 34, 37]]⟩,
  ⟨[(2, 5)], 2, [8, 38], [[37, 38, 40], [7, 8, 40]]⟩,
  ⟨[(2, 6)], 1, [24, 25], [[24, 25, 33]]⟩,
  ⟨[(3, 7)], 2, [23, 26], [[23, 24, 27], [26, 27, 29]]⟩,
  ⟨[(2, 7)], 1, [39, 43], [[38, 39, 43]]⟩,
  ⟨[(3, 8)], 1, [21, 22], [[21, 22, 25]]⟩,
  ⟨[(7, 8)], 2, [18, 20], [[19, 20, 39], [18, 19, 22]]⟩,
  ⟨[(3, 9)], 1, [44, 45], [[43, 44, 45]]⟩,
  ⟨[(3, 9)], 2, [15, 17], [[15, 16, 20], [16, 17, 45]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [6, 12], [[6, 8, 11], [11, 12, 44]]⟩,
  ⟨[(5, 9)], 2, [10, 13], [[10, 12, 14], [13, 14, 17]]⟩,
  ⟨[(0, 1), (2, 5), (3, 9), (4, 10), (5, 9), (6, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[19178577, 566353, 145, 273, 74833, 4177, 34378916945, 1151640657, 4, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [21], [], [], [], [20, 21], [], [2], [], [], [0], [], [], [0, 1], [], [], [4], [], [8], [], [], [8, 9], [], [11], [], [11, 12], [], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [8, 9, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16], [], [11, 12, 17], [0, 1, 2, 3, 4, 5, 6, 7, 10, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 10], [4, 7], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 22], [19, 20, 21], [0, 1, 2, 3, 5, 6], [2, 3], [0, 1, 5], [11, 12, 17, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 19, 20, 21, 22, 23, 26, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 19, 20, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 28], [28]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3245


open D3245
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3245
namespace Bench.D3886
namespace D3886
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 17), (3, 4), (3, 12), (3, 16), (3, 17), (4, 5), (4, 16), (5, 6), (5, 15), (5, 16), (6, 7), (6, 15), (7, 8), (7, 15), (7, 19), (8, 9), (8, 19), (9, 10), (9, 13), (9, 14), (9, 19), (9, 20), (10, 11), (10, 20), (11, 18), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 18), (13, 20), (14, 15), (14, 19), (15, 16), (15, 19), (17, 18), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [32, 47], [[31, 32, 47]]⟩,
  ⟨[(0, 2)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 46], [[4, 5, 46]]⟩,
  ⟨[(0, 4)], 1, [40, 41], [[40, 41, 47]]⟩,
  ⟨[(0, 5)], 2, [33, 37], [[37, 38, 46], [33, 38, 40]]⟩,
  ⟨[], 1, [9, 11], [[9, 11, 37]]⟩,
  ⟨[(3, 5)], 2, [3, 6], [[6, 7, 11], [3, 4, 7]]⟩,
  ⟨[(4, 6)], 1, [34, 39], [[33, 34, 39]]⟩,
  ⟨[(0, 6)], 2, [26, 28], [[25, 28, 41], [25, 26, 39]]⟩,
  ⟨[(3, 7)], 1, [10, 36], [[9, 10, 36]]⟩,
  ⟨[(0, 7)], 2, [42, 44], [[35, 36, 44], [34, 35, 42]]⟩,
  ⟨[(6, 8)], 2, [27, 45], [[26, 27, 43], [42, 43, 45]]⟩,
  ⟨[(7, 8)], 1, [22, 23], [[22, 23, 27]]⟩,
  ⟨[(7, 8)], 2, [19, 20], [[19, 21, 23], [20, 21, 45]]⟩,
  ⟨[(1, 8), (3, 9)], 2, [24, 29], [[29, 30, 32], [24, 28, 30]]⟩,
  ⟨[(6, 9)], 1, [15, 16], [[15, 16, 44]]⟩,
  ⟨[(3, 10)], 2, [14, 17], [[17, 18, 20], [14, 15, 18]]⟩,
  ⟨[(0, 9), (3, 10)], 2, [8, 12], [[8, 10, 13], [12, 13, 16]]⟩,
  ⟨[(0, 2), (1, 5), (2, 4), (3, 9), (4, 10), (5, 10), (6, 9), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 38424905, 71979337, 37193, 1097, 17, 4, 2249033, 273305929],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [25], [], [19], [], [], [], [18, 19], [], [0], [], [], [0, 1], [], [3], [], [2, 3], [], [], [7], [], [], [], [7, 9], [], [], [6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [5, 6], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14], [0, 1, 4, 12, 14], [14], [18, 19, 20], [18, 19, 20, 21, 24, 25], [16], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25], [15], [2, 3, 7, 8, 9, 10, 11], [7, 9, 10], [0, 1, 4], [2, 3, 8], [24, 25], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3886


open D3886
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3886
namespace Bench.D3905
namespace D3905
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 16), (1, 20), (2, 3), (2, 16), (3, 4), (3, 16), (3, 17), (4, 5), (4, 17), (5, 6), (5, 12), (5, 17), (6, 7), (6, 12), (6, 13), (6, 21), (7, 8), (7, 21), (8, 9), (8, 18), (8, 21), (9, 10), (9, 14), (9, 18), (10, 11), (10, 14), (10, 19), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 18), (13, 21), (14, 15), (14, 18), (14, 19), (15, 16), (15, 19), (15, 20), (16, 17), (16, 20), (18, 21), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [41, 43, 45], [[41, 43, 45]]⟩,
  ⟨[], 1, [46, 50], [[45, 46, 50]]⟩,
  ⟨[(2, 3)], 1, [44, 48], [[44, 46, 48]]⟩,
  ⟨[(0, 4)], 2, [34, 36], [[34, 35, 41], [35, 36, 44]]⟩,
  ⟨[(2, 4)], 1, [31, 32], [[31, 32, 50]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(0, 4)], 2, [0, 4], [[0, 2, 5], [4, 5, 48]]⟩,
  ⟨[(0, 4), (1, 5)], 2, [28, 29], [[29, 30, 43], [28, 30, 31]]⟩,
  ⟨[(3, 5)], 1, [33, 38], [[33, 34, 38]]⟩,
  ⟨[], 1, [39, 42], [[38, 39, 42]]⟩,
  ⟨[(3, 6)], 2, [25, 27], [[25, 26, 29], [26, 27, 42]]⟩,
  ⟨[(3, 7)], 1, [40, 49], [[39, 40, 49]]⟩,
  ⟨[(5, 8)], 2, [17, 19], [[18, 19, 40], [17, 18, 33]]⟩,
  ⟨[(3, 7), (5, 8)], 2, [22, 24], [[23, 24, 49], [22, 23, 27]]⟩,
  ⟨[(2, 8)], 1, [37, 47], [[36, 37, 47]]⟩,
  ⟨[(3, 9)], 2, [13, 15], [[14, 15, 37], [13, 14, 17]]⟩,
  ⟨[(2, 8), (5, 9)], 2, [16, 20], [[16, 19, 21], [20, 21, 24]]⟩,
  ⟨[(3, 9)], 1, [9, 10], [[9, 10, 47]]⟩,
  ⟨[(5, 9)], 2, [8, 11], [[8, 10, 12], [11, 12, 15]]⟩,
  ⟨[(1, 9), (5, 10)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(1, 9), (2, 10), (3, 9), (4, 5), (5, 10), (6, 8), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 272713, 72427849, 34359757129, 17, 1097, 9513289, 1112615241, 4, 534857],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [21], [], [1], [], [0, 1], [], [], [2], [], [], [2, 3], [], [8], [], [], [], [5], [], [], [5, 6], [], [], [11], [], [15], [], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29], [8, 13], [5, 6, 8, 10, 11, 12, 13, 14, 16, 17, 18], [], [0, 1, 2, 3, 4, 7, 9], [2, 3, 7], [5, 6, 10, 11, 12, 14, 16, 17], [5, 6, 10, 12, 14], [12], [5, 6, 8, 10, 11, 12, 13, 14, 16, 17, 18, 25], [11, 16], [15, 19], [0, 1, 2, 3, 4, 7, 9, 26], [5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 25, 29], [0, 1, 2, 3, 4, 7, 9, 21, 22, 26, 27], [0, 1, 4], [21, 22], [5, 6, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3905


open D3905
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3905
namespace Bench.D3906
namespace D3906
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 13), (1, 20), (2, 3), (2, 12), (2, 13), (3, 4), (3, 12), (3, 14), (4, 5), (4, 14), (5, 6), (5, 14), (5, 15), (6, 7), (6, 15), (7, 8), (7, 15), (7, 18), (8, 9), (8, 18), (8, 19), (9, 10), (9, 17), (9, 19), (9, 21), (10, 11), (10, 21), (11, 20), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 17), (13, 20), (14, 15), (15, 16), (15, 18), (16, 17), (16, 18), (16, 19), (17, 19), (17, 20), (17, 21), (18, 19), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [26, 27, 46], [[26, 27, 46]]⟩,
  ⟨[(1, 2)], 1, [22, 24], [[22, 24, 27]]⟩,
  ⟨[(1, 3)], 1, [43, 45], [[43, 45, 46]]⟩,
  ⟨[(1, 3)], 2, [23, 44], [[23, 24, 49], [44, 45, 49]]⟩,
  ⟨[], 1, [41, 42], [[41, 42, 44]]⟩,
  ⟨[(1, 5)], 2, [35, 37], [[35, 36, 41], [36, 37, 43]]⟩,
  ⟨[(0, 5)], 1, [28, 48], [[26, 28, 48]]⟩,
  ⟨[(0, 6)], 1, [33, 38], [[33, 37, 38]]⟩,
  ⟨[(0, 6)], 2, [39, 50], [[38, 39, 47], [47, 48, 50]]⟩,
  ⟨[(6, 7)], 1, [4, 5], [[4, 5, 39]]⟩,
  ⟨[(0, 8)], 2, [3, 7], [[3, 4, 8], [7, 8, 33]]⟩,
  ⟨[(0, 8)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(6, 8)], 2, [32], [[31, 32, 50]]⟩,
  ⟨[(1, 7), (3, 8)], 2, [19, 20], [[19, 21, 23], [20, 21, 42]]⟩,
  ⟨[(0, 8)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(4, 8)], 2, [11, 40], [[34, 35, 40], [10, 11, 34]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 40]]⟩,
  ⟨[(8, 10)], 2, [9, 12], [[12, 13, 15], [9, 11, 13]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [25, 29], [[25, 28, 30], [29, 30, 32]]⟩,
  ⟨[(0, 9), (8, 10)], 2, [14, 17], [[17, 18, 20], [14, 16, 18]]⟩,
  ⟨[(0, 6), (2, 4), (4, 5), (5, 9), (6, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 17, 2121, 70217, 68719476873, 71979593, 2249289, 17453641, 4, 273306185],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [14], [], [], [15], [], [9], [], [], [5], [], [4, 5], [], [], [1], [], [0, 1], [], [], [10], [], [], [], [28], [], [], [2], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3], [15, 16], [8, 9], [4, 5, 6, 7, 8, 9], [], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 20, 22, 23, 24, 25, 26, 27, 28, 29], [14, 17], [4, 5, 6], [4, 5, 6, 7, 8, 9, 22], [0, 1, 11], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 22, 24, 25, 26, 27, 28, 29], [0, 1, 4, 5, 6, 7, 8, 9, 11, 22, 24], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 22, 24, 25, 26], [28, 29], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 29], [21], [10, 25], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3906


open D3906
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3906
namespace Bench.D5077
namespace D5077
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 19), (1, 2), (1, 12), (1, 13), (1, 14), (2, 3), (2, 14), (2, 17), (3, 4), (3, 17), (4, 5), (4, 17), (4, 20), (5, 6), (5, 15), (5, 20), (6, 7), (6, 15), (7, 8), (7, 13), (7, 15), (7, 16), (8, 9), (8, 16), (9, 10), (9, 16), (9, 18), (10, 11), (10, 18), (10, 19), (11, 19), (12, 13), (12, 18), (12, 19), (13, 14), (13, 15), (13, 16), (13, 18), (13, 20), (14, 17), (14, 20), (15, 20), (16, 18), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 3, 36], [[2, 3, 36]]⟩,
  ⟨[], 1, [35, 47], [[35, 36, 47]]⟩,
  ⟨[(0, 3)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(2, 3)], 2, [6, 40], [[34, 35, 40], [5, 6, 34]]⟩,
  ⟨[(3, 4)], 1, [7, 37], [[6, 7, 37]]⟩,
  ⟨[(4, 5)], 1, [4, 9], [[4, 7, 9]]⟩,
  ⟨[], 1, [10, 42], [[9, 10, 42]]⟩,
  ⟨[(4, 6)], 2, [41, 46], [[42, 43, 46], [37, 41, 43]]⟩,
  ⟨[(0, 7)], 1, [31, 32], [[31, 32, 47]]⟩,
  ⟨[(3, 8)], 1, [39, 45], [[39, 40, 45]]⟩,
  ⟨[(7, 8)], 2, [27, 28], [[28, 29, 45], [27, 29, 31]]⟩,
  ⟨[(1, 9)], 1, [33], [[1, 3, 33]]⟩,
  ⟨[(3, 8)], 2, [30], [[30, 32, 33]]⟩,
  ⟨[(6, 8)], 1, [38, 44], [[38, 41, 44]]⟩,
  ⟨[(7, 9)], 2, [23, 24], [[22, 24, 39], [22, 23, 38]]⟩,
  ⟨[(0, 9)], 1, [14, 15], [[14, 15, 46]]⟩,
  ⟨[(7, 9)], 2, [13, 17], [[13, 15, 18], [17, 18, 44]]⟩,
  ⟨[(4, 9), (7, 10)], 2, [8, 11], [[8, 10, 12], [11, 12, 14]]⟩,
  ⟨[(7, 9), (8, 10)], 2, [16, 19], [[16, 17, 20], [19, 20, 23]]⟩,
  ⟨[(0, 9), (1, 10)], 2, [21, 25], [[21, 24, 26], [25, 26, 28]]⟩,
  ⟨[(0, 2), (1, 5), (2, 7), (3, 8), (5, 7), (6, 7), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 65, 129, 141585, 17377553, 1041, 573122833, 8, 35089],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [25], [], [], [], [21], [], [], [4], [], [4, 5], [], [], [], [6], [], [2], [], [2, 3, 4, 5, 6, 7, 8, 10, 11, 18, 19, 20, 21, 22], [2, 3], [], [], [0], [], [0, 1], [], [], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25], [27], [22], [4, 5, 6, 7, 8, 11, 18, 19, 20, 21, 22], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 18, 19, 20, 21, 22], [4, 5, 8, 18, 19, 20, 21, 22], [20, 21], [4, 5, 8, 18, 20, 21], [6, 7], [0, 1, 14], [4, 5, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5077


open D5077
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5077
namespace Bench.D5095
namespace D5095
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 16), (0, 20), (1, 2), (1, 12), (2, 3), (2, 12), (2, 13), (3, 4), (3, 13), (4, 5), (4, 13), (4, 14), (5, 6), (5, 14), (5, 18), (6, 7), (6, 18), (7, 8), (7, 15), (7, 17), (7, 18), (8, 9), (8, 17), (8, 19), (9, 10), (9, 19), (10, 11), (10, 19), (10, 20), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (14, 15), (14, 18), (15, 17), (15, 18), (16, 17), (16, 19), (16, 20), (17, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 37, 41], [[35, 37, 41]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 41]]⟩,
  ⟨[(0, 3)], 1, [34, 39], [[34, 35, 39]]⟩,
  ⟨[(2, 3)], 2, [23, 40], [[21, 23, 42], [39, 40, 42]]⟩,
  ⟨[(1, 4)], 1, [36, 43], [[36, 37, 43]]⟩,
  ⟨[], 1, [44, 46], [[43, 44, 46]]⟩,
  ⟨[(5, 6)], 1, [45, 47], [[44, 45, 47]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 47]]⟩,
  ⟨[], 1, [29, 32], [[29, 31, 32]]⟩,
  ⟨[], 1, [4], [[1, 4, 32]]⟩,
  ⟨[(6, 8)], 2, [3], [[3, 4, 45]]⟩,
  ⟨[(4, 7)], 2, [2], [[2, 3, 36]]⟩,
  ⟨[(0, 6), (5, 7)], 2, [20, 26], [[20, 22, 25], [25, 26, 46]]⟩,
  ⟨[(4, 6)], 2, [24, 27], [[27, 28, 30], [24, 26, 28]]⟩,
  ⟨[(3, 7)], 1, [18, 19], [[18, 19, 23]]⟩,
  ⟨[(1, 7)], 2, [15, 16], [[15, 17, 19], [16, 17, 40]]⟩,
  ⟨[(2, 8)], 1, [33, 38], [[33, 34, 38]]⟩,
  ⟨[(2, 8)], 2, [12, 13], [[12, 14, 16], [13, 14, 38]]⟩,
  ⟨[(2, 9)], 1, [8, 9], [[8, 9, 33]]⟩,
  ⟨[(5, 10)], 2, [0, 5], [[5, 6, 8], [0, 2, 6]]⟩,
  ⟨[(2, 9), (5, 10)], 2, [7, 10], [[7, 9, 11], [10, 11, 13]]⟩,
  ⟨[(0, 2), (1, 5), (2, 9), (3, 10), (4, 8), (5, 7), (6, 7), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 545, 17569, 2397345, 8, 4494497, 136353, 68457633, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [3], [], [2, 3], [], [], [0], [], [0, 1], [], [], [5], [], [], [8], [], [], [], [8, 10], [], [13], [], [], [12], [], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4], [0, 1, 2, 3, 4, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 24, 25], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 24, 25, 26, 27], [0, 1, 6], [5, 8, 9, 10, 23, 24], [5, 9], [26], [8, 10, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 21, 22, 23, 24, 25, 26, 27], [16], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5095


open D5095
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5095
namespace Bench.D5096
namespace D5096
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (0, 15), (0, 18), (1, 2), (1, 13), (1, 14), (1, 19), (2, 3), (2, 19), (3, 4), (3, 19), (3, 20), (4, 5), (4, 20), (5, 6), (5, 17), (5, 20), (6, 7), (6, 12), (6, 17), (7, 8), (7, 12), (8, 9), (8, 12), (8, 16), (9, 10), (9, 16), (10, 11), (10, 16), (10, 18), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 15), (14, 17), (14, 19), (15, 16), (15, 18), (16, 18), (17, 19), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 32], [[1, 4, 32]]⟩,
  ⟨[(0, 1)], 1, [3, 43], [[3, 4, 43]]⟩,
  ⟨[(0, 2)], 1, [29, 31], [[29, 31, 32]]⟩,
  ⟨[(0, 2)], 2, [30, 42], [[42, 43, 44], [30, 31, 44]]⟩,
  ⟨[(1, 3)], 1, [2, 39], [[2, 3, 39]]⟩,
  ⟨[(1, 3)], 2, [33, 36], [[33, 35, 39], [35, 36, 42]]⟩,
  ⟨[(1, 4)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[(3, 4)], 2, [7, 34], [[33, 34, 38], [6, 7, 38]]⟩,
  ⟨[], 1, [37, 40], [[34, 37, 40]]⟩,
  ⟨[(4, 5)], 2, [8, 45], [[40, 41, 45], [7, 8, 41]]⟩,
  ⟨[(1, 6)], 1, [25, 26], [[25, 26, 36]]⟩,
  ⟨[(6, 7)], 1, [22, 23], [[22, 23, 25]]⟩,
  ⟨[(4, 7)], 2, [19, 21], [[19, 20, 23], [20, 21, 37]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 21]]⟩,
  ⟨[(1, 8)], 2, [18, 47], [[17, 18, 46], [45, 46, 47]]⟩,
  ⟨[(2, 8), (6, 9)], 2, [24, 27], [[24, 26, 28], [27, 28, 30]]⟩,
  ⟨[(6, 9)], 1, [12, 13], [[12, 13, 47]]⟩,
  ⟨[(5, 10)], 2, [5, 9], [[9, 10, 12], [5, 8, 10]]⟩,
  ⟨[(2, 9), (5, 10)], 2, [11, 14], [[11, 13, 15], [14, 15, 18]]⟩,
  ⟨[(0, 3), (1, 2), (2, 5), (3, 9), (4, 10), (6, 7), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1133089, 4, 129, 8, 71911969, 150049, 16, 257, 8737],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [19], [], [], [], [3], [], [2, 3], [], [], [0], [], [], [0, 1], [], [], [9], [], [10], [], [10, 12], [], [], [5], [], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 7, 8, 9, 11, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 7, 8, 9, 11, 14, 15, 16], [0, 1, 2, 3, 4, 7, 8, 9, 11, 14, 15, 16, 17, 18, 19, 20, 22], [10, 12, 13], [9, 11], [18, 19], [22], [0, 1, 2, 3, 4, 7, 8, 14, 15], [15], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [26], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26], [0, 1, 2, 3, 4, 7, 8], [0, 1, 7], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5096


open D5096
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5096
noncomputable def D3190seed1_0 := weave 18 Bench.D3190.init Bench.D3245.init
noncomputable def D3190seed1_1 := weave 18 Bench.D3886.init Bench.D3905.init
noncomputable def D3190seed1_2 := weave 18 Bench.D3906.init Bench.D5077.init
noncomputable def D3190seed1_3 := weave 18 Bench.D5095.init Bench.D5096.init
noncomputable def D3190seed2_0 := weave 19 D3190seed1_0 D3190seed1_1
noncomputable def D3190seed2_1 := weave 19 D3190seed1_2 D3190seed1_3
noncomputable def D3190seed3_0 := weave 20 D3190seed2_0 D3190seed2_1
theorem D3190v0 : Verified Wide12x3.dims Wide12x3.wires D3190seed3_0 0 D3190seed3_0 := start _ _ _
theorem D3190ck7 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 7 D3190seed3_0 = true := by decide +kernel
theorem D3190v7 : Verified Wide12x3.dims Wide12x3.wires D3190seed3_0 7 (validMask Wide12x3.dims) := chunk_verified (n:=7) Wide12x3.good Wide12x3.perm D3190v0 D3190ck7
theorem D3190split3_0 : Full Wide12x2.dims Wide12x2.wires D3190seed2_0 7 ∧ Full Wide12x2.dims Wide12x2.wires D3190seed2_1 7 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D3190v7
theorem D3190split2_0 : Full Wide12x1.dims Wide12x1.wires D3190seed1_0 7 ∧ Full Wide12x1.dims Wide12x1.wires D3190seed1_1 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D3190split3_0.1
theorem D3190split2_1 : Full Wide12x1.dims Wide12x1.wires D3190seed1_2 7 ∧ Full Wide12x1.dims Wide12x1.wires D3190seed1_3 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D3190split3_0.2
theorem D3190split1_0 : Full gs net Bench.D3190.init 7 ∧ Full gs net Bench.D3245.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3190split2_0.1
theorem D3190split1_1 : Full gs net Bench.D3886.init 7 ∧ Full gs net Bench.D3905.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3190split2_0.2
theorem D3190split1_2 : Full gs net Bench.D3906.init 7 ∧ Full gs net Bench.D5077.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3190split2_1.1
theorem D3190split1_3 : Full gs net Bench.D5095.init 7 ∧ Full gs net Bench.D5096.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D3190split2_1.2
theorem Bench.D3190.result : Certified Bench.D3190.D3190.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3190.program_ok routing D3190split1_0.1
#print axioms Bench.D3190.result
theorem Bench.D3245.result : Certified Bench.D3245.D3245.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3245.program_ok routing D3190split1_0.2
#print axioms Bench.D3245.result
theorem Bench.D3886.result : Certified Bench.D3886.D3886.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3886.program_ok routing D3190split1_1.1
#print axioms Bench.D3886.result
theorem Bench.D3905.result : Certified Bench.D3905.D3905.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3905.program_ok routing D3190split1_1.2
#print axioms Bench.D3905.result
theorem Bench.D3906.result : Certified Bench.D3906.D3906.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3906.program_ok routing D3190split1_2.1
#print axioms Bench.D3906.result
theorem Bench.D5077.result : Certified Bench.D5077.D5077.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5077.program_ok routing D3190split1_2.2
#print axioms Bench.D5077.result
theorem Bench.D5095.result : Certified Bench.D5095.D5095.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5095.program_ok routing D3190split1_3.1
#print axioms Bench.D5095.result
theorem Bench.D5096.result : Certified Bench.D5096.D5096.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5096.program_ok routing D3190split1_3.2
#print axioms Bench.D5096.result
