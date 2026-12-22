import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D5575
namespace D5575
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (0, 16), (1, 2), (1, 12), (2, 3), (2, 12), (2, 20), (3, 4), (3, 20), (4, 5), (4, 20), (4, 21), (5, 6), (5, 15), (5, 21), (6, 7), (6, 13), (6, 15), (7, 8), (7, 13), (7, 18), (8, 9), (8, 18), (9, 10), (9, 17), (9, 18), (9, 19), (10, 11), (10, 19), (11, 16), (11, 19), (12, 13), (12, 14), (12, 16), (12, 20), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (14, 15), (14, 20), (14, 21), (15, 21), (16, 17), (16, 19), (17, 18), (17, 19), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [26, 28, 49], [[26, 28, 49]]⟩,
  ⟨[], 1, [46, 47], [[46, 47, 49]]⟩,
  ⟨[(1, 3)], 1, [25, 30], [[25, 28, 30]]⟩,
  ⟨[(1, 3)], 2, [29, 31], [[31, 32, 47], [29, 30, 32]]⟩,
  ⟨[], 1, [3], [[1, 3, 31]]⟩,
  ⟨[], 1, [2, 35], [[2, 3, 35]]⟩,
  ⟨[(2, 4)], 2, [33, 40], [[39, 40, 46], [33, 35, 39]]⟩,
  ⟨[(0, 4)], 2, [27, 41], [[26, 27, 48], [40, 41, 48]]⟩,
  ⟨[(4, 5)], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[(4, 5)], 2, [20, 21], [[21, 22, 41], [20, 22, 24]]⟩,
  ⟨[(0, 6)], 1, [34, 37], [[33, 34, 37]]⟩,
  ⟨[(0, 7)], 1, [17, 18], [[17, 18, 21]]⟩,
  ⟨[(0, 7)], 2, [19, 42], [[18, 19, 38], [37, 38, 42]]⟩,
  ⟨[(6, 8)], 1, [36, 43], [[34, 36, 43]]⟩,
  ⟨[(6, 8)], 2, [45, 50], [[43, 44, 50], [42, 44, 45]]⟩,
  ⟨[(7, 9)], 2, [14, 16], [[15, 16, 45], [14, 15, 19]]⟩,
  ⟨[(7, 8)], 2, [11, 12], [[11, 13, 16], [12, 13, 50]]⟩,
  ⟨[(6, 9)], 1, [7, 8], [[7, 8, 36]]⟩,
  ⟨[(2, 10)], 2, [0, 4], [[0, 2, 5], [4, 5, 7]]⟩,
  ⟨[(2, 9), (6, 10)], 2, [6, 9], [[6, 8, 10], [9, 10, 12]]⟩,
  ⟨[(0, 2), (1, 6), (2, 9), (3, 10), (4, 8), (5, 7), (6, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 281169, 17179869188, 35409, 8, 76696145, 4344401, 278022737, 273, 8785],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [2], [], [2, 3], [], [], [0], [], [0, 1], [], [], [], [5], [], [], [8], [], [14], [], [], [17], [], [], [17, 18], [], [], [27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29], [26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15], [], [23], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [8, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 22, 23], [14, 16, 17, 18, 19, 20], [14, 16], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11], [2, 3, 4, 11], [0, 1, 2, 3, 4, 6, 9, 11], [5, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 28, 29], [17, 18, 19], [29], [0, 1, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5575


open D5575
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5575
namespace Bench.D5579
namespace D5579
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 14), (0, 19), (1, 2), (1, 14), (2, 3), (2, 14), (2, 16), (3, 4), (3, 16), (4, 5), (4, 13), (4, 16), (5, 6), (5, 13), (5, 21), (6, 7), (6, 21), (7, 8), (7, 20), (7, 21), (8, 9), (8, 18), (8, 20), (9, 10), (9, 12), (9, 18), (10, 11), (10, 12), (10, 17), (10, 19), (11, 19), (12, 13), (12, 15), (12, 17), (12, 18), (13, 14), (13, 15), (13, 16), (13, 17), (13, 21), (14, 16), (14, 17), (14, 19), (15, 18), (15, 20), (15, 21), (17, 19), (18, 20), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 32], [[1, 3, 32]]⟩,
  ⟨[(0, 1)], 1, [2, 44], [[2, 3, 44]]⟩,
  ⟨[], 1, [43, 48], [[43, 44, 48]]⟩,
  ⟨[(0, 2)], 2, [28, 30], [[30, 31, 48], [28, 31, 32]]⟩,
  ⟨[], 1, [29, 35], [[29, 30, 35]]⟩,
  ⟨[(0, 3)], 2, [33, 37], [[33, 35, 40], [37, 40, 43]]⟩,
  ⟨[(3, 4)], 1, [34, 38], [[33, 34, 38]]⟩,
  ⟨[(0, 5)], 1, [25, 26], [[25, 26, 29]]⟩,
  ⟨[(4, 5)], 2, [27, 45], [[26, 27, 36], [34, 36, 45]]⟩,
  ⟨[], 1, [46, 49], [[45, 46, 49]]⟩,
  ⟨[(0, 7)], 2, [41, 50], [[46, 47, 50], [38, 41, 47]]⟩,
  ⟨[(0, 6), (5, 7)], 2, [22, 24], [[23, 24, 49], [22, 23, 27]]⟩,
  ⟨[(3, 7)], 1, [39, 42], [[37, 39, 42]]⟩,
  ⟨[(7, 8)], 1, [12, 13], [[12, 13, 39]]⟩,
  ⟨[(0, 9)], 2, [11, 16], [[15, 16, 41], [11, 12, 15]]⟩,
  ⟨[(3, 8), (5, 9)], 2, [19, 21], [[20, 21, 50], [19, 20, 24]]⟩,
  ⟨[(5, 8)], 2, [14, 17], [[17, 18, 21], [14, 16, 18]]⟩,
  ⟨[(7, 9)], 1, [7, 8], [[7, 8, 42]]⟩,
  ⟨[(0, 9)], 2, [6, 9], [[6, 8, 10], [9, 10, 13]]⟩,
  ⟨[(0, 9), (1, 10)], 2, [0, 4], [[4, 5, 7], [0, 2, 5]]⟩,
  ⟨[(0, 9), (1, 10), (2, 9), (3, 10), (4, 10), (5, 8), (6, 7), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[71977553, 4689, 4, 17251846737, 273, 1112164945, 9062993, 8, 1198673, 68177],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [1], [], [0, 1], [], [], [2], [], [], [2, 3], [], [10], [], [], [6], [], [], [5, 6], [], [], [8], [], [], [14], [], [20], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 21], [], [20, 24], [14, 18], [0, 1, 2, 3, 4, 11, 12], [5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19], [2, 3, 11], [5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24], [9, 10], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [28], [14, 18, 19], [8, 13, 14, 17, 18, 19], [5, 6, 7, 8, 13, 14, 15, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28], [8, 13], [5, 6, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5579


open D5579
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5579
namespace Bench.D6331
namespace D6331
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 15), (0, 21), (1, 2), (1, 12), (1, 21), (2, 3), (2, 12), (3, 4), (3, 12), (3, 16), (4, 5), (4, 16), (5, 6), (5, 16), (5, 18), (6, 7), (6, 17), (6, 18), (7, 8), (7, 17), (7, 19), (8, 9), (8, 19), (8, 20), (9, 10), (9, 20), (10, 11), (10, 13), (10, 20), (11, 13), (11, 15), (12, 14), (12, 16), (12, 18), (12, 21), (13, 14), (13, 15), (13, 17), (13, 18), (13, 19), (13, 20), (14, 15), (14, 18), (14, 21), (15, 21), (16, 18), (17, 18), (17, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[(0, 1)], 1, [3, 46], [[2, 3, 46]]⟩,
  ⟨[], 1, [43, 45], [[43, 45, 46]]⟩,
  ⟨[(0, 3)], 2, [31, 37], [[31, 32, 38], [37, 38, 43]]⟩,
  ⟨[(1, 3)], 1, [0, 6], [[0, 3, 6]]⟩,
  ⟨[(0, 3)], 2, [5, 33], [[33, 36, 45], [5, 6, 36]]⟩,
  ⟨[(1, 3)], 2, [35, 40], [[37, 40, 44], [33, 35, 44]]⟩,
  ⟨[], 1, [39, 48], [[39, 40, 48]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 48]]⟩,
  ⟨[(5, 6)], 1, [17, 21], [[17, 18, 21]]⟩,
  ⟨[(4, 6)], 2, [22, 41], [[21, 22, 49], [39, 41, 49]]⟩,
  ⟨[(6, 7)], 1, [20, 24], [[20, 22, 24]]⟩,
  ⟨[(6, 7)], 2, [25, 42], [[24, 25, 50], [41, 42, 50]]⟩,
  ⟨[(2, 7)], 2, [28, 30], [[29, 30, 42], [28, 29, 31]]⟩,
  ⟨[(2, 7)], 2, [23, 26], [[26, 27, 30], [23, 25, 27]]⟩,
  ⟨[(3, 8)], 1, [34, 47], [[34, 35, 47]]⟩,
  ⟨[(5, 8)], 2, [14, 15], [[15, 16, 47], [14, 16, 19]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 15]]⟩,
  ⟨[(5, 9)], 2, [9, 10], [[9, 11, 13], [10, 11, 34]]⟩,
  ⟨[(1, 9)], 2, [4, 7], [[7, 8, 10], [4, 5, 8]]⟩,
  ⟨[(1, 9), (2, 10), (3, 9), (4, 5), (5, 8), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[33, 613569169, 8589934625, 4, 2193, 283281, 70289, 4346513, 34755217, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [24], [], [1], [], [0, 1], [], [], [2], [], [2, 4], [], [], [], [6], [], [17], [], [], [14], [], [], [9], [], [], [8, 9], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [], [0, 1, 3], [0, 1, 2, 3, 4, 5, 7], [23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28], [8, 9, 10, 12, 13, 14, 15, 16, 17], [6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19], [8, 9, 10, 12, 13, 14], [8, 9, 10], [22, 23, 24, 27, 28], [0, 1, 2, 3, 4, 5, 7, 21], [22, 23, 24], [28], [2, 4, 5], [6, 18], [15, 17], [12, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D6331


open D6331
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D6331
namespace Bench.D7252
namespace D7252
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 14), (0, 17), (1, 2), (1, 14), (2, 3), (2, 14), (2, 15), (3, 4), (3, 15), (4, 5), (4, 15), (4, 16), (5, 6), (5, 13), (5, 16), (6, 7), (6, 13), (6, 18), (7, 8), (7, 18), (7, 20), (8, 9), (8, 19), (8, 20), (9, 10), (9, 19), (10, 11), (10, 17), (10, 19), (11, 17), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (12, 20), (13, 16), (13, 18), (14, 15), (15, 16), (17, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 38, 42], [[33, 38, 42]]⟩,
  ⟨[(0, 2)], 1, [36, 41], [[33, 36, 41]]⟩,
  ⟨[(0, 3)], 1, [19, 20], [[19, 20, 42]]⟩,
  ⟨[(0, 4)], 2, [15, 17], [[16, 17, 41], [15, 16, 19]]⟩,
  ⟨[(0, 4)], 1, [18, 22], [[18, 20, 22]]⟩,
  ⟨[(1, 4)], 2, [23, 40], [[38, 40, 46], [22, 23, 46]]⟩,
  ⟨[], 1, [39, 47], [[39, 40, 47]]⟩,
  ⟨[(5, 6)], 1, [37, 45], [[37, 39, 45]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 45]]⟩,
  ⟨[(7, 8)], 1, [29, 32], [[29, 30, 32]]⟩,
  ⟨[], 1, [4], [[1, 4, 32]]⟩,
  ⟨[(6, 8)], 2, [2], [[2, 4, 37]]⟩,
  ⟨[(4, 7), (5, 8)], 2, [21, 25], [[25, 26, 47], [21, 23, 26]]⟩,
  ⟨[(2, 8)], 1, [35, 44], [[35, 36, 44]]⟩,
  ⟨[(0, 8)], 2, [12, 13], [[13, 14, 44], [12, 14, 17]]⟩,
  ⟨[(0, 8), (5, 9)], 2, [3, 43], [[2, 3, 34], [34, 35, 43]]⟩,
  ⟨[(2, 8), (4, 9)], 2, [24, 27], [[24, 25, 28], [27, 28, 31]]⟩,
  ⟨[(4, 9)], 1, [8, 9], [[8, 9, 43]]⟩,
  ⟨[(2, 10)], 2, [0, 5], [[5, 6, 8], [0, 3, 6]]⟩,
  ⟨[(2, 9), (5, 10)], 2, [7, 10], [[7, 9, 11], [10, 11, 13]]⟩,
  ⟨[(0, 2), (1, 5), (2, 9), (3, 10), (4, 9), (5, 10), (6, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 70817, 8, 545, 17569, 16, 1086625, 35951777, 8688801],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [3], [], [2, 3], [], [], [0], [], [0, 1], [], [], [], [10], [], [24], [], [], [22], [], [], [], [13], [], [5], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 23, 26], [7], [2, 3, 4, 7, 8], [0, 1, 2, 3, 4, 7, 8, 9, 11], [14], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 20, 21, 22, 23, 24, 25, 26, 27], [10, 23], [24, 25], [2, 3, 4], [0, 1, 9], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [21, 22], [12, 13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7252


open D7252
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7252
namespace Bench.D7254
namespace D7254
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 12), (1, 17), (2, 3), (2, 12), (3, 4), (3, 12), (3, 16), (4, 5), (4, 16), (5, 6), (5, 15), (5, 16), (6, 7), (6, 15), (6, 19), (7, 8), (7, 19), (8, 9), (8, 13), (8, 14), (8, 19), (8, 20), (9, 10), (9, 20), (10, 11), (10, 18), (10, 20), (11, 17), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 18), (13, 20), (14, 15), (14, 19), (15, 16), (15, 19), (17, 18), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 37], [[4, 5, 37]]⟩,
  ⟨[(0, 2)], 2, [32, 38], [[31, 32, 46], [37, 38, 46]]⟩,
  ⟨[], 1, [33, 40], [[33, 38, 40]]⟩,
  ⟨[], 1, [41, 47], [[40, 41, 47]]⟩,
  ⟨[(4, 5)], 1, [22, 25], [[22, 25, 41]]⟩,
  ⟨[(3, 6)], 2, [23, 34], [[22, 23, 39], [33, 34, 39]]⟩,
  ⟨[(5, 6)], 1, [24, 43], [[23, 24, 43]]⟩,
  ⟨[(5, 6)], 2, [35, 45], [[42, 43, 45], [34, 35, 42]]⟩,
  ⟨[(2, 6), (4, 7)], 2, [28, 30], [[29, 30, 47], [28, 29, 32]]⟩,
  ⟨[(3, 6)], 2, [21, 26], [[21, 25, 27], [26, 27, 30]]⟩,
  ⟨[(4, 7)], 1, [17, 18], [[17, 18, 45]]⟩,
  ⟨[(5, 7)], 2, [16, 19], [[16, 18, 20], [19, 20, 24]]⟩,
  ⟨[(2, 8)], 1, [36, 44], [[35, 36, 44]]⟩,
  ⟨[(8, 9)], 1, [9, 10], [[9, 10, 36]]⟩,
  ⟨[(0, 10)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(5, 9), (8, 10)], 2, [13, 15], [[13, 14, 17], [14, 15, 44]]⟩,
  ⟨[(0, 9)], 2, [8, 11], [[8, 10, 12], [11, 12, 15]]⟩,
  ⟨[(0, 1), (1, 5), (2, 8), (3, 9), (4, 10), (6, 7), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 4794697, 8989001, 18761, 1097, 4, 606677321, 272713, 34154825],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [26], [], [5], [], [4, 5], [], [], [0], [], [], [0, 1], [], [2], [], [], [8], [], [], [], [8, 9], [], [], [11], [], [], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17], [0, 1, 3, 4, 5, 6, 7], [4, 5, 6], [25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22], [18], [11, 12, 13, 20, 21], [20], [2, 8, 9, 10, 15, 17], [8, 9, 17], [0, 1, 3], [2, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26], [11, 12, 13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7254


open D7254
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7254
namespace Bench.D7260
namespace D7260
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 14), (0, 15), (1, 2), (1, 15), (1, 20), (2, 3), (2, 20), (3, 4), (3, 16), (3, 17), (3, 20), (4, 5), (4, 17), (4, 18), (5, 6), (5, 18), (6, 7), (6, 18), (6, 19), (7, 8), (7, 19), (8, 9), (8, 12), (8, 19), (9, 10), (9, 12), (9, 13), (10, 11), (10, 13), (11, 13), (11, 14), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (14, 15), (15, 16), (15, 20), (16, 17), (16, 20), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[(0, 1)], 1, [3, 41], [[2, 3, 41]]⟩,
  ⟨[(0, 2)], 1, [31, 40], [[31, 32, 40]]⟩,
  ⟨[(0, 2)], 2, [33, 35], [[34, 35, 41], [33, 34, 40]]⟩,
  ⟨[], 1, [36, 42], [[35, 36, 42]]⟩,
  ⟨[], 1, [43, 45], [[42, 43, 45]]⟩,
  ⟨[], 1, [10, 12], [[10, 12, 45]]⟩,
  ⟨[(3, 6)], 2, [11, 37], [[10, 11, 44], [36, 37, 44]]⟩,
  ⟨[(1, 5), (4, 6)], 2, [0, 6], [[0, 3, 5], [5, 6, 43]]⟩,
  ⟨[(3, 5)], 2, [4, 7], [[4, 6, 8], [7, 8, 12]]⟩,
  ⟨[(1, 6)], 1, [9, 14], [[9, 11, 14]]⟩,
  ⟨[(4, 6)], 2, [15, 38], [[14, 15, 46], [37, 38, 46]]⟩,
  ⟨[], 1, [39, 47], [[38, 39, 47]]⟩,
  ⟨[(7, 8)], 1, [24, 25], [[24, 25, 39]]⟩,
  ⟨[(2, 9)], 2, [23, 28], [[23, 24, 27], [27, 28, 33]]⟩,
  ⟨[(0, 8)], 2, [26, 29], [[29, 30, 31], [26, 28, 30]]⟩,
  ⟨[(6, 9)], 1, [13, 17], [[13, 15, 17]]⟩,
  ⟨[(7, 9)], 2, [16, 20], [[16, 17, 19], [19, 20, 47]]⟩,
  ⟨[(2, 9)], 2, [18, 21], [[18, 20, 22], [21, 22, 25]]⟩,
  ⟨[(0, 3), (1, 5), (2, 5), (3, 4), (4, 7), (6, 9), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[19210897, 279257745, 4, 8, 1169, 2193, 33425, 1122961, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [16], [], [], [14], [], [], [], [14, 15], [], [13], [], [], [4], [], [2, 4], [], [], [0], [], [], [0, 1], [], [7], [], [], [6], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [7, 8], [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26], [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 18, 19], [0, 1, 2, 3, 4, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 9, 10], [0, 1, 9], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26], [26], [14, 15, 16, 17, 20, 21], [16, 17], [18], [14, 15, 20], [11, 13], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7260


open D7260
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7260
namespace Bench.D7264
namespace D7264
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 17), (1, 20), (2, 3), (2, 17), (3, 4), (3, 12), (3, 16), (3, 17), (4, 5), (4, 16), (5, 6), (5, 15), (5, 16), (6, 7), (6, 14), (6, 15), (7, 8), (7, 13), (7, 14), (8, 9), (8, 13), (9, 10), (9, 12), (9, 13), (9, 19), (10, 11), (10, 19), (10, 21), (11, 20), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (14, 15), (15, 16), (17, 18), (17, 20), (18, 19), (18, 20), (18, 21), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 45], [[4, 5, 45]]⟩,
  ⟨[], 1, [44, 47], [[44, 45, 47]]⟩,
  ⟨[(0, 3)], 2, [33, 48], [[47, 48, 50], [32, 33, 50]]⟩,
  ⟨[(0, 4)], 1, [38, 39], [[38, 39, 44]]⟩,
  ⟨[(0, 4)], 2, [40, 49], [[39, 40, 46], [46, 48, 49]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 49]]⟩,
  ⟨[(4, 6)], 2, [25, 26], [[25, 28, 30], [26, 28, 40]]⟩,
  ⟨[(3, 5), (4, 6)], 2, [29], [[29, 31, 33]]⟩,
  ⟨[(0, 5)], 1, [9, 11], [[9, 11, 38]]⟩,
  ⟨[(5, 6)], 1, [10, 37], [[9, 10, 37]]⟩,
  ⟨[], 1, [36, 43], [[36, 37, 43]]⟩,
  ⟨[(7, 8)], 1, [35, 42], [[35, 36, 42]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 42]]⟩,
  ⟨[(7, 9)], 2, [14, 16], [[15, 16, 43], [14, 15, 19]]⟩,
  ⟨[(4, 9), (8, 10)], 2, [27, 41], [[26, 27, 34], [34, 35, 41]]⟩,
  ⟨[(2, 9), (5, 10)], 2, [3, 6], [[6, 7, 11], [3, 4, 7]]⟩,
  ⟨[(6, 9), (8, 10)], 2, [8, 12], [[8, 10, 13], [12, 13, 16]]⟩,
  ⟨[(2, 10)], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[(5, 10)], 2, [20, 22], [[20, 21, 24], [21, 22, 41]]⟩,
  ⟨[(7, 10)], 2, [17], [[17, 18, 22]]⟩,
  ⟨[(0, 1), (1, 6), (2, 8), (3, 9), (4, 8), (5, 8), (6, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 2249033, 282953, 37193, 1097, 17, 549755814473, 278024521, 4, 2190627145],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [28], [], [7], [], [], [], [6, 7], [], [4], [], [], [4, 5], [], [], [11], [], [], [0], [], [1], [], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15], [1, 3], [], [], [18], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [17], [0, 2, 4, 5, 9, 10, 11, 12, 13, 14, 15], [4, 5, 10, 11, 12, 13, 14, 15], [4, 5, 10, 14, 15], [15], [6, 7, 16], [], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 19], [0, 2], [11, 12], [4, 5, 10], [6, 7, 16, 23], [27, 28], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 19, 21], [6, 7, 16, 23, 26, 27, 28], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22], [18, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7264


open D7264
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7264
namespace Bench.D7266
namespace D7266
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 16), (0, 20), (1, 2), (1, 16), (2, 3), (2, 12), (2, 15), (2, 16), (3, 4), (3, 15), (4, 5), (4, 14), (4, 15), (5, 6), (5, 13), (5, 14), (6, 7), (6, 13), (7, 8), (7, 12), (7, 13), (7, 19), (8, 9), (8, 19), (9, 10), (9, 18), (9, 19), (10, 11), (10, 18), (10, 21), (11, 20), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (14, 15), (16, 17), (16, 20), (17, 18), (17, 20), (17, 21), (18, 19), (18, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [45, 47, 49], [[45, 47, 49]]⟩,
  ⟨[(1, 2)], 1, [46, 50], [[46, 47, 50]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 50]]⟩,
  ⟨[(1, 3)], 2, [29, 30], [[29, 31, 33], [30, 31, 49]]⟩,
  ⟨[(1, 4)], 1, [3], [[1, 3, 32]]⟩,
  ⟨[(2, 3)], 2, [2, 43], [[43, 44, 46], [2, 3, 44]]⟩,
  ⟨[(0, 3)], 2, [37, 39], [[38, 39, 45], [37, 38, 43]]⟩,
  ⟨[(1, 4)], 1, [26, 27], [[26, 27, 30]]⟩,
  ⟨[(1, 4)], 2, [28, 40], [[39, 40, 48], [27, 28, 48]]⟩,
  ⟨[(0, 5)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(3, 5)], 2, [4, 7], [[4, 5, 9], [7, 9, 37]]⟩,
  ⟨[(0, 6)], 1, [21, 23], [[21, 23, 40]]⟩,
  ⟨[(4, 6)], 2, [20, 24], [[20, 23, 25], [24, 25, 28]]⟩,
  ⟨[(4, 7)], 1, [22, 34], [[21, 22, 34]]⟩,
  ⟨[(0, 8)], 1, [8, 36], [[7, 8, 36]]⟩,
  ⟨[(0, 8)], 2, [41, 42], [[34, 35, 41], [35, 36, 42]]⟩,
  ⟨[], 1, [13, 14], [[13, 14, 42]]⟩,
  ⟨[(8, 10)], 2, [12, 16], [[12, 13, 17], [16, 17, 41]]⟩,
  ⟨[(7, 9)], 2, [15, 18], [[15, 16, 19], [18, 19, 22]]⟩,
  ⟨[(0, 9), (8, 10)], 2, [6, 10], [[10, 11, 14], [6, 8, 11]]⟩,
  ⟨[(0, 3), (1, 5), (2, 9), (3, 10), (4, 7), (5, 10), (6, 8), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 70737, 9297, 273, 4, 274877907089, 152343633, 8688721, 8, 2232718417],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [16], [], [], [], [14, 16], [], [1], [], [], [0, 1], [], [], [4], [], [2], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 3], [], [], [11], [], [], [11, 12], [], [19], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29], [25], [0, 1, 4, 5, 6, 7, 8, 9], [0, 1, 6, 8, 9], [9], [14, 15, 16], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13], [4, 5], [0, 1, 6], [14, 15, 16, 21], [23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 20], [14, 15, 16, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 26, 29], [11, 12, 18], [19, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7266


open D7266
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7266
noncomputable def D5575seed1_0 := weave 18 Bench.D5575.init Bench.D5579.init
noncomputable def D5575seed1_1 := weave 18 Bench.D6331.init Bench.D7252.init
noncomputable def D5575seed1_2 := weave 18 Bench.D7254.init Bench.D7260.init
noncomputable def D5575seed1_3 := weave 18 Bench.D7264.init Bench.D7266.init
noncomputable def D5575seed2_0 := weave 19 D5575seed1_0 D5575seed1_1
noncomputable def D5575seed2_1 := weave 19 D5575seed1_2 D5575seed1_3
noncomputable def D5575seed3_0 := weave 20 D5575seed2_0 D5575seed2_1
theorem D5575v0 : Verified Wide12x3.dims Wide12x3.wires D5575seed3_0 0 D5575seed3_0 := start _ _ _
theorem D5575ck7 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 7 D5575seed3_0 = true := by decide +kernel
theorem D5575v7 : Verified Wide12x3.dims Wide12x3.wires D5575seed3_0 7 (validMask Wide12x3.dims) := chunk_verified (n:=7) Wide12x3.good Wide12x3.perm D5575v0 D5575ck7
theorem D5575split3_0 : Full Wide12x2.dims Wide12x2.wires D5575seed2_0 7 ∧ Full Wide12x2.dims Wide12x2.wires D5575seed2_1 7 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D5575v7
theorem D5575split2_0 : Full Wide12x1.dims Wide12x1.wires D5575seed1_0 7 ∧ Full Wide12x1.dims Wide12x1.wires D5575seed1_1 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D5575split3_0.1
theorem D5575split2_1 : Full Wide12x1.dims Wide12x1.wires D5575seed1_2 7 ∧ Full Wide12x1.dims Wide12x1.wires D5575seed1_3 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D5575split3_0.2
theorem D5575split1_0 : Full gs net Bench.D5575.init 7 ∧ Full gs net Bench.D5579.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5575split2_0.1
theorem D5575split1_1 : Full gs net Bench.D6331.init 7 ∧ Full gs net Bench.D7252.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5575split2_0.2
theorem D5575split1_2 : Full gs net Bench.D7254.init 7 ∧ Full gs net Bench.D7260.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5575split2_1.1
theorem D5575split1_3 : Full gs net Bench.D7264.init 7 ∧ Full gs net Bench.D7266.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5575split2_1.2
theorem Bench.D5575.result : Certified Bench.D5575.D5575.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5575.program_ok routing D5575split1_0.1
#print axioms Bench.D5575.result
theorem Bench.D5579.result : Certified Bench.D5579.D5579.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5579.program_ok routing D5575split1_0.2
#print axioms Bench.D5579.result
theorem Bench.D6331.result : Certified Bench.D6331.D6331.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D6331.program_ok routing D5575split1_1.1
#print axioms Bench.D6331.result
theorem Bench.D7252.result : Certified Bench.D7252.D7252.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7252.program_ok routing D5575split1_1.2
#print axioms Bench.D7252.result
theorem Bench.D7254.result : Certified Bench.D7254.D7254.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7254.program_ok routing D5575split1_2.1
#print axioms Bench.D7254.result
theorem Bench.D7260.result : Certified Bench.D7260.D7260.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7260.program_ok routing D5575split1_2.2
#print axioms Bench.D7260.result
theorem Bench.D7264.result : Certified Bench.D7264.D7264.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7264.program_ok routing D5575split1_3.1
#print axioms Bench.D7264.result
theorem Bench.D7266.result : Certified Bench.D7266.D7266.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7266.program_ok routing D5575split1_3.2
#print axioms Bench.D7266.result
