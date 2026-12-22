import Wide12x2
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D7241
namespace D7241
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 13), (0, 20), (1, 2), (1, 12), (1, 13), (1, 17), (2, 3), (2, 17), (2, 19), (3, 4), (3, 19), (4, 5), (4, 18), (4, 19), (4, 21), (5, 6), (5, 21), (6, 7), (6, 12), (6, 15), (6, 21), (7, 8), (7, 15), (8, 9), (8, 14), (8, 15), (9, 10), (9, 14), (9, 16), (10, 11), (10, 16), (10, 20), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 21), (13, 16), (13, 20), (14, 15), (14, 16), (16, 20), (17, 18), (17, 19), (18, 19), (18, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [5, 7, 39], [[5, 7, 39]]⟩,
  ⟨[], 1, [40, 47], [[39, 40, 47]]⟩,
  ⟨[], 1, [48, 49], [[47, 48, 49]]⟩,
  ⟨[(1, 4)], 2, [4, 10], [[4, 7, 9], [9, 10, 48]]⟩,
  ⟨[(1, 4)], 1, [14, 15], [[14, 15, 49]]⟩,
  ⟨[(2, 5)], 2, [16, 41], [[14, 16, 50], [40, 41, 50]]⟩,
  ⟨[(0, 5)], 1, [6, 35], [[5, 6, 35]]⟩,
  ⟨[], 1, [38, 42], [[35, 38, 42]]⟩,
  ⟨[], 1, [43, 46], [[42, 43, 46]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 46]]⟩,
  ⟨[], 1, [31, 34], [[31, 33, 34]]⟩,
  ⟨[], 1, [3], [[1, 3, 34]]⟩,
  ⟨[(7, 9)], 2, [2], [[2, 3, 43]]⟩,
  ⟨[(5, 8)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(4, 8)], 1, [13, 18], [[13, 16, 18]]⟩,
  ⟨[(0, 8)], 2, [17, 20], [[17, 18, 22], [20, 22, 41]]⟩,
  ⟨[], 1, [21, 37], [[20, 21, 37]]⟩,
  ⟨[(6, 9)], 2, [44, 45], [[36, 37, 44], [36, 38, 45]]⟩,
  ⟨[(5, 9)], 2, [28, 29], [[28, 30, 32], [29, 30, 45]]⟩,
  ⟨[(1, 9), (2, 10)], 2, [8, 11], [[8, 10, 12], [11, 12, 15]]⟩,
  ⟨[(2, 9), (5, 10)], 2, [25, 27], [[25, 26, 29], [26, 27, 44]]⟩,
  ⟨[(6, 9)], 2, [19, 23], [[23, 24, 27], [19, 21, 24]]⟩,
  ⟨[(0, 4), (1, 3), (3, 5), (5, 8), (6, 9), (7, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[33, 4, 76163345, 2238737, 1116350737, 129, 18705, 1041, 8, 67857],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [14], [], [], [25], [], [], [4], [], [], [4, 5], [], [], [13], [], [4, 5, 11, 12, 13, 22, 23, 24, 25, 26, 27, 28, 29], [], [11, 13], [], [1], [], [], [0, 1], [], [2], [], [], [6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [14, 21], [0, 1, 3, 4, 5, 8, 10, 11, 12, 13, 22, 23, 24, 25, 26, 27, 28, 29], [4, 5, 10, 11, 12, 13, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 22, 23, 24, 25, 26, 27, 28, 29], [29], [4, 5, 24, 25, 26, 27, 28, 29], [4, 5, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [15], [0, 1, 3], [2, 7], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [4, 5, 24, 25, 26, 27], [25, 26], [4, 5, 24], [22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7241


open D7241
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7241
namespace Bench.D7242
namespace D7242
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 13), (0, 20), (1, 2), (1, 12), (1, 13), (1, 17), (2, 3), (2, 17), (3, 4), (3, 17), (3, 18), (3, 19), (4, 5), (4, 19), (5, 6), (5, 19), (5, 21), (6, 7), (6, 12), (6, 15), (6, 21), (7, 8), (7, 15), (8, 9), (8, 14), (8, 15), (9, 10), (9, 14), (9, 16), (10, 11), (10, 16), (10, 20), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 21), (13, 16), (13, 20), (14, 15), (14, 16), (16, 20), (17, 18), (18, 19), (18, 21), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [20, 22, 41], [[20, 22, 41]]⟩,
  ⟨[], 1, [40, 49], [[40, 41, 49]]⟩,
  ⟨[], 1, [48, 50], [[48, 49, 50]]⟩,
  ⟨[(1, 3)], 2, [16, 17], [[16, 18, 22], [17, 18, 50]]⟩,
  ⟨[], 0, [5, 6, 35], [[5, 6, 35]]⟩,
  ⟨[(6, 7)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[(6, 8)], 1, [38, 42], [[35, 38, 42]]⟩,
  ⟨[(6, 8)], 2, [3, 46], [[42, 43, 46], [2, 3, 43]]⟩,
  ⟨[(2, 8), (5, 9)], 2, [7, 47], [[5, 7, 39], [39, 40, 47]]⟩,
  ⟨[(8, 9)], 1, [4, 9], [[4, 7, 9]]⟩,
  ⟨[(8, 9)], 2, [8, 12], [[11, 12, 47], [8, 9, 11]]⟩,
  ⟨[(1, 9)], 2, [13], [[12, 13, 48]]⟩,
  ⟨[(4, 8)], 2, [10, 14], [[14, 15, 17], [10, 13, 15]]⟩,
  ⟨[(2, 9)], 1, [34], [[1, 3, 34]]⟩,
  ⟨[(5, 8)], 2, [31, 32], [[31, 33, 34], [32, 33, 46]]⟩,
  ⟨[(6, 9)], 1, [36, 45], [[36, 38, 45]]⟩,
  ⟨[(6, 9)], 2, [28, 29], [[29, 30, 45], [28, 30, 32]]⟩,
  ⟨[(0, 9), (6, 10)], 2, [21, 44], [[20, 21, 37], [36, 37, 44]]⟩,
  ⟨[(6, 9)], 2, [25, 27], [[25, 26, 29], [26, 27, 44]]⟩,
  ⟨[(6, 9)], 2, [19, 23], [[19, 21, 24], [23, 24, 27]]⟩,
  ⟨[(0, 7), (1, 4), (2, 4), (3, 5), (6, 9), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[33, 4, 76104977, 2180369, 1116292369, 129, 4369, 8465, 8, 279825],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [23], [], [], [17], [], [16, 17], [], [], [], [13], [], [12, 13], [], [], [12, 13, 14, 15, 16, 17, 18, 19, 25, 26, 27, 28, 29], [], [25], [], [0], [], [], [0, 1], [], [2], [], [], [7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [23, 24], [0, 1, 3, 4, 5, 12, 13, 14, 15, 16, 17, 18, 19, 25, 26, 27, 28, 29], [4, 12, 13, 14, 15, 16, 17, 18, 19, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 8, 12, 13, 14, 15, 16, 17, 18, 19, 25, 26, 27, 28, 29], [18], [15, 16, 17, 18, 19], [12, 13, 14, 15, 16, 17, 18, 19, 26, 27, 28], [0, 1, 2, 3, 4, 5, 6, 8, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29], [21], [0, 1, 3], [2, 6], [0, 1, 2, 3, 4, 5, 6, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [15, 16, 17], [14], [12, 13, 14, 26, 27], [12, 13, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7242


open D7242
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7242
namespace Bench.D7246
namespace D7246
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 14), (0, 18), (1, 2), (1, 14), (2, 3), (2, 12), (2, 14), (2, 19), (3, 4), (3, 19), (3, 21), (4, 5), (4, 21), (5, 6), (5, 13), (5, 17), (5, 21), (6, 7), (6, 13), (7, 8), (7, 12), (7, 13), (7, 16), (8, 9), (8, 16), (9, 10), (9, 15), (9, 16), (9, 20), (10, 11), (10, 20), (11, 18), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 17), (14, 18), (15, 16), (15, 18), (15, 20), (17, 19), (17, 21), (18, 20), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [25, 26, 29], [[25, 26, 29]]⟩,
  ⟨[(1, 2)], 1, [21, 24], [[21, 24, 26]]⟩,
  ⟨[(1, 3)], 1, [28, 44], [[28, 29, 44]]⟩,
  ⟨[(1, 3)], 2, [22, 37], [[22, 24, 38], [37, 38, 44]]⟩,
  ⟨[(1, 4)], 1, [30, 46], [[28, 30, 46]]⟩,
  ⟨[(1, 4)], 2, [40, 49], [[45, 46, 49], [37, 40, 45]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 49]]⟩,
  ⟨[(5, 6)], 1, [3], [[1, 3, 33]]⟩,
  ⟨[(4, 5)], 2, [2, 36], [[2, 3, 43], [36, 40, 43]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 36]]⟩,
  ⟨[(5, 6)], 2, [0, 4], [[4, 5, 8], [0, 2, 5]]⟩,
  ⟨[(1, 6), (4, 7)], 2, [27, 31], [[31, 32, 34], [27, 30, 32]]⟩,
  ⟨[(3, 7)], 1, [23, 35], [[22, 23, 35]]⟩,
  ⟨[], 1, [39, 42], [[35, 39, 42]]⟩,
  ⟨[(5, 9)], 2, [9, 47], [[39, 41, 47], [7, 9, 41]]⟩,
  ⟨[], 1, [48, 50], [[47, 48, 50]]⟩,
  ⟨[(5, 10)], 2, [16, 18], [[17, 18, 48], [16, 17, 42]]⟩,
  ⟨[(5, 9), (8, 10)], 2, [6, 12], [[11, 12, 50], [6, 9, 11]]⟩,
  ⟨[(5, 9), (7, 10)], 2, [15, 19], [[15, 16, 20], [19, 20, 23]]⟩,
  ⟨[(7, 9), (8, 10)], 2, [10, 13], [[10, 12, 14], [13, 14, 18]]⟩,
  ⟨[(0, 1), (1, 4), (2, 5), (3, 9), (4, 10), (5, 7), (6, 8), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 74833, 4, 304653393, 17343569, 140369, 8, 529, 1109959761, 4177],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [16], [], [], [15, 16], [], [], [5], [], [], [0], [], [], [], [0, 1], [], [2], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [2, 3], [], [], [28], [], [], [28, 29], [], [], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29], [13, 14], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11], [15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 25], [0, 1, 4, 5, 6, 8, 9, 10], [15, 16, 17, 18, 19], [10], [7], [18], [27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 23, 25, 26, 27, 28, 29], [24], [0, 1, 4, 5, 6, 8], [0, 1, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29], [4, 5]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7246


open D7246
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7246
namespace Bench.D7247
namespace D7247
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 14), (0, 18), (1, 2), (1, 14), (2, 3), (2, 12), (2, 14), (2, 19), (3, 4), (3, 19), (4, 5), (4, 17), (4, 19), (4, 21), (5, 6), (5, 21), (6, 7), (6, 13), (6, 21), (7, 8), (7, 12), (7, 13), (7, 16), (8, 9), (8, 16), (9, 10), (9, 15), (9, 16), (9, 20), (10, 11), (10, 20), (11, 18), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 17), (13, 21), (14, 18), (15, 16), (15, 18), (15, 20), (17, 19), (17, 21), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [28, 29, 45], [[28, 29, 45]]⟩,
  ⟨[], 1, [37, 38], [[37, 38, 45]]⟩,
  ⟨[(2, 3)], 1, [40, 46], [[37, 40, 46]]⟩,
  ⟨[(0, 3)], 2, [30, 50], [[46, 47, 50], [28, 30, 47]]⟩,
  ⟨[(2, 4)], 1, [22, 24], [[22, 24, 38]]⟩,
  ⟨[(4, 5)], 1, [23, 35], [[22, 23, 35]]⟩,
  ⟨[], 1, [39, 42], [[35, 39, 42]]⟩,
  ⟨[(6, 7)], 1, [41, 48], [[39, 41, 48]]⟩,
  ⟨[(6, 8)], 1, [43, 49], [[42, 43, 49]]⟩,
  ⟨[(6, 8)], 2, [14, 15], [[13, 15, 49], [13, 14, 48]]⟩,
  ⟨[(5, 8), (6, 9)], 2, [18, 20], [[19, 20, 43], [18, 19, 23]]⟩,
  ⟨[(2, 9)], 1, [33, 34], [[33, 34, 50]]⟩,
  ⟨[(9, 10)], 1, [3], [[1, 3, 33]]⟩,
  ⟨[(0, 9)], 2, [2, 36], [[2, 3, 44], [36, 40, 44]]⟩,
  ⟨[(7, 9)], 2, [8, 9], [[7, 8, 36], [7, 9, 41]]⟩,
  ⟨[(7, 10)], 2, [0, 4], [[4, 5, 8], [0, 2, 5]]⟩,
  ⟨[(5, 9), (7, 10)], 2, [6, 10], [[10, 11, 14], [6, 9, 11]]⟩,
  ⟨[(1, 9), (4, 10)], 2, [21, 25], [[21, 24, 26], [25, 26, 29]]⟩,
  ⟨[(2, 9), (6, 10)], 2, [12, 16], [[12, 15, 17], [16, 17, 20]]⟩,
  ⟨[(0, 9), (3, 10)], 2, [27, 31], [[27, 30, 32], [31, 32, 34]]⟩,
  ⟨[(0, 5), (1, 7), (2, 7), (3, 4), (4, 5), (6, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 595025, 4, 304419921, 17110097, 9297, 8, 529, 1109726289, 33873],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [9], [], [], [8, 9], [], [], [7], [], [], [6, 7], [], [], [2], [], [], [2, 3], [], [2, 3, 6, 7, 11, 16, 17, 18, 19, 20, 21, 22, 23], [17], [], [], [4], [], [], [4, 5], [], [], [0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1], [2, 3, 6, 7, 11, 16, 18, 19, 20, 21, 22], [8, 9, 10], [2, 3, 4, 5, 6, 7, 11, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 29], [2, 3, 6, 7, 11, 16, 17, 18, 19, 20, 21, 22, 23, 24], [6, 7, 11, 19, 21], [8, 9, 10, 12, 13], [11], [2, 3, 16, 18, 20], [2, 3, 16], [12], [4, 5, 29], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29], [26], [6, 7, 19], [18], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7247


open D7247
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7247
noncomputable def D7241seed1_0 := weave 18 Bench.D7241.init Bench.D7242.init
noncomputable def D7241seed1_1 := weave 18 Bench.D7246.init Bench.D7247.init
noncomputable def D7241seed2_0 := weave 19 D7241seed1_0 D7241seed1_1
theorem D7241v0 : Verified Wide12x2.dims Wide12x2.wires D7241seed2_0 0 D7241seed2_0 := start _ _ _
theorem D7241ck9 : checkChunk Wide12x2.dims Wide12x2.wires (validMask Wide12x2.dims) 9 D7241seed2_0 = true := by decide +kernel
theorem D7241v9 : Verified Wide12x2.dims Wide12x2.wires D7241seed2_0 9 (validMask Wide12x2.dims) := chunk_verified (n:=9) Wide12x2.good Wide12x2.perm D7241v0 D7241ck9
theorem D7241split2_0 : Full Wide12x1.dims Wide12x1.wires D7241seed1_0 9 ∧ Full Wide12x1.dims Wide12x1.wires D7241seed1_1 9 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D7241v9
theorem D7241split1_0 : Full gs net Bench.D7241.init 9 ∧ Full gs net Bench.D7242.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D7241split2_0.1
theorem D7241split1_1 : Full gs net Bench.D7246.init 9 ∧ Full gs net Bench.D7247.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D7241split2_0.2
theorem Bench.D7241.result : Certified Bench.D7241.D7241.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7241.program_ok routing D7241split1_0.1
#print axioms Bench.D7241.result
theorem Bench.D7242.result : Certified Bench.D7242.D7242.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7242.program_ok routing D7241split1_0.2
#print axioms Bench.D7242.result
theorem Bench.D7246.result : Certified Bench.D7246.D7246.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7246.program_ok routing D7241split1_1.1
#print axioms Bench.D7246.result
theorem Bench.D7247.result : Certified Bench.D7247.D7247.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7247.program_ok routing D7241split1_1.2
#print axioms Bench.D7247.result
