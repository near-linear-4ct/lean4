import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0031
namespace D0031
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 18), (1, 19), (2, 3), (2, 19), (3, 4), (3, 13), (3, 19), (4, 5), (4, 12), (4, 13), (4, 17), (5, 6), (5, 14), (5, 17), (6, 7), (6, 14), (7, 8), (7, 14), (7, 15), (8, 9), (8, 15), (9, 10), (9, 15), (9, 16), (10, 11), (10, 12), (10, 16), (10, 20), (11, 18), (11, 20), (12, 13), (12, 16), (12, 17), (12, 20), (13, 18), (13, 19), (13, 20), (14, 15), (14, 17), (15, 16), (15, 17), (16, 17), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[], 1, [33, 47], [[32, 33, 47]]⟩,
  ⟨[], 1, [38, 40], [[38, 40, 47]]⟩,
  ⟨[(2, 3)], 1, [39, 46], [[38, 39, 46]]⟩,
  ⟨[(0, 3)], 2, [0, 5], [[4, 5, 46], [0, 2, 4]]⟩,
  ⟨[(0, 4)], 1, [9, 10], [[9, 10, 39]]⟩,
  ⟨[(0, 4)], 2, [3, 6], [[6, 7, 10], [3, 5, 7]]⟩,
  ⟨[(1, 5)], 1, [28, 31], [[28, 31, 33]]⟩,
  ⟨[(2, 5)], 2, [29, 34], [[29, 31, 37], [34, 37, 40]]⟩,
  ⟨[(0, 5)], 2, [8, 12], [[8, 9, 13], [12, 13, 34]]⟩,
  ⟨[], 1, [14, 36], [[12, 14, 36]]⟩,
  ⟨[(0, 6)], 2, [30, 45], [[29, 30, 35], [35, 36, 45]]⟩,
  ⟨[], 1, [43, 44], [[43, 44, 45]]⟩,
  ⟨[], 1, [41, 42], [[41, 42, 44]]⟩,
  ⟨[(0, 8)], 2, [11, 16], [[11, 14, 17], [16, 17, 42]]⟩,
  ⟨[(6, 8), (7, 9)], 2, [25, 26], [[25, 27, 30], [26, 27, 43]]⟩,
  ⟨[(7, 9)], 1, [15, 19], [[15, 16, 19]]⟩,
  ⟨[(0, 9)], 2, [18, 22], [[18, 19, 21], [21, 22, 41]]⟩,
  ⟨[(7, 9)], 2, [20, 23], [[23, 24, 26], [20, 22, 24]]⟩,
  ⟨[(0, 3), (1, 4), (2, 4), (3, 5), (4, 6), (6, 7), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4425, 585, 67913, 4491593, 143952201, 16713, 4, 33, 2190772553],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [23], [], [], [20], [], [], [19, 20], [], [], [14], [], [], [], [7], [], [4], [], [2, 4], [], [], [1], [], [0, 1], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [5], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [18], [14, 15], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16], [19, 20, 21, 22, 23, 24], [19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [2, 3, 4], [7, 8], [0, 1, 6], [2, 3, 4, 7, 8, 9], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10], [22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0031


open D0031
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0031
namespace Bench.D0138
namespace D0138
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 18), (3, 4), (3, 12), (3, 18), (4, 5), (4, 12), (4, 13), (4, 17), (5, 6), (5, 13), (6, 7), (6, 13), (6, 16), (7, 8), (7, 15), (7, 16), (8, 9), (8, 15), (9, 10), (9, 14), (9, 15), (10, 11), (10, 14), (10, 17), (10, 19), (11, 19), (11, 20), (12, 17), (12, 18), (12, 19), (13, 16), (13, 17), (14, 15), (14, 16), (14, 17), (15, 16), (16, 17), (17, 19), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [28, 31, 32], [[28, 31, 32]]⟩,
  ⟨[(1, 2)], 1, [30, 44], [[30, 31, 44]]⟩,
  ⟨[(1, 3)], 1, [33, 47], [[32, 33, 47]]⟩,
  ⟨[(1, 4)], 1, [34, 36], [[34, 36, 44]]⟩,
  ⟨[(1, 4)], 2, [35, 46], [[35, 36, 45], [45, 46, 47]]⟩,
  ⟨[(3, 5)], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(3, 4)], 2, [0, 4], [[0, 2, 5], [4, 5, 46]]⟩,
  ⟨[(3, 5)], 1, [9, 10], [[9, 10, 35]]⟩,
  ⟨[(3, 5)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(1, 5), (3, 6)], 2, [8, 14], [[12, 14, 34], [8, 9, 12]]⟩,
  ⟨[(2, 6)], 1, [29, 41], [[29, 30, 41]]⟩,
  ⟨[], 1, [40, 43], [[40, 41, 43]]⟩,
  ⟨[(2, 7)], 2, [13, 37], [[37, 38, 43], [13, 14, 38]]⟩,
  ⟨[(2, 8)], 1, [39, 42], [[39, 40, 42]]⟩,
  ⟨[(6, 9)], 2, [25, 27], [[26, 27, 39], [25, 26, 29]]⟩,
  ⟨[(6, 9)], 1, [21, 22], [[21, 22, 42]]⟩,
  ⟨[(6, 10)], 2, [20, 23], [[23, 24, 27], [20, 21, 24]]⟩,
  ⟨[(2, 9), (6, 10)], 2, [17, 18], [[18, 19, 37], [17, 19, 22]]⟩,
  ⟨[(7, 9)], 2, [11, 15], [[15, 16, 18], [11, 13, 16]]⟩,
  ⟨[(0, 4), (2, 3), (3, 5), (4, 9), (5, 10), (6, 7), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 8521, 76712265, 2263369, 559433, 16713, 17, 2190641481, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [19], [], [17], [], [], [16, 17], [], [15], [], [], [], [1], [], [0, 1], [], [], [], [3], [], [5], [], [], [4, 5], [], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [], [27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27], [14, 15], [16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 24, 26], [0, 1, 2], [11], [4, 5, 7], [3, 4, 5, 6, 7, 9], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12], [3, 6], [0, 1, 2, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 24, 26], [19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0138


open D0138
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0138
namespace Bench.D0141
namespace D0141
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 13), (1, 14), (1, 17), (1, 21), (2, 3), (2, 14), (2, 19), (3, 4), (3, 19), (4, 5), (4, 12), (4, 19), (5, 6), (5, 12), (5, 13), (5, 20), (6, 7), (6, 20), (7, 8), (7, 15), (7, 20), (8, 9), (8, 15), (8, 16), (9, 10), (9, 16), (9, 18), (10, 11), (10, 18), (11, 18), (11, 21), (12, 13), (12, 14), (12, 19), (13, 14), (13, 17), (13, 20), (14, 19), (15, 16), (15, 17), (15, 20), (16, 17), (16, 18), (17, 18), (17, 20), (17, 21), (18, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [26, 27, 42], [[26, 27, 42]]⟩,
  ⟨[(0, 2)], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[(0, 3)], 1, [43, 45], [[42, 43, 45]]⟩,
  ⟨[(0, 4)], 2, [24, 48], [[23, 24, 44], [43, 44, 48]]⟩,
  ⟨[], 1, [39, 40], [[39, 40, 48]]⟩,
  ⟨[(4, 5)], 1, [4, 6], [[4, 6, 39]]⟩,
  ⟨[(0, 6)], 1, [46, 47], [[45, 46, 47]]⟩,
  ⟨[(0, 6)], 2, [7, 50], [[47, 49, 50], [6, 7, 49]]⟩,
  ⟨[(0, 6), (1, 7)], 2, [25, 30], [[25, 27, 29], [29, 30, 46]]⟩,
  ⟨[(5, 7)], 1, [5, 38], [[4, 5, 38]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 38]]⟩,
  ⟨[(4, 9)], 2, [17, 19], [[17, 18, 35], [18, 19, 40]]⟩,
  ⟨[(1, 9)], 1, [33, 34], [[33, 34, 50]]⟩,
  ⟨[], 1, [2], [[1, 2, 34]]⟩,
  ⟨[(0, 9)], 2, [0], [[0, 2, 7]]⟩,
  ⟨[(0, 8), (5, 9)], 2, [28, 31], [[31, 32, 33], [28, 30, 32]]⟩,
  ⟨[(0, 9)], 1, [13, 14], [[13, 14, 17]]⟩,
  ⟨[(4, 9)], 2, [15, 41], [[14, 15, 37], [36, 37, 41]]⟩,
  ⟨[(7, 9)], 2, [3, 10], [[9, 10, 41], [3, 5, 9]]⟩,
  ⟨[(7, 9)], 2, [8, 11], [[8, 10, 12], [11, 12, 15]]⟩,
  ⟨[(1, 9), (3, 10)], 2, [16, 20], [[16, 19, 21], [20, 21, 24]]⟩,
  ⟨[(0, 5), (1, 7), (2, 7), (5, 9), (6, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18697, 17, 33, 9513225, 139536649, 65, 1112615177, 1033, 534793, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [], [11], [], [5], [], [], [2], [], [], [2, 3], [], [8], [2, 3, 4, 5, 6, 7, 8, 14, 16, 17], [], [], [0], [], [], [0, 1], [], [28], [], [], [18], [], [], [10], [9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3, 4, 5, 6, 7, 16, 17], [2, 3, 4, 5, 6, 7], [2, 3, 6], [17], [23], [2, 3, 4, 5, 6, 7, 8, 14, 15, 16, 17], [4, 5], [28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 15, 16, 17, 23, 24, 25, 26], [0, 1, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 15, 16, 17, 23, 24, 25, 26, 27, 28, 29], [18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3, 4, 5, 6, 7, 8, 14, 15, 16, 17, 23, 24], [11, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0141


open D0141
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0141
namespace Bench.D0177
namespace D0177
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 18), (2, 19), (3, 4), (3, 18), (4, 5), (4, 15), (4, 16), (4, 18), (5, 6), (5, 16), (6, 7), (6, 13), (6, 16), (7, 8), (7, 12), (7, 13), (8, 9), (8, 12), (9, 10), (9, 12), (9, 14), (10, 11), (10, 14), (10, 17), (11, 17), (11, 20), (12, 13), (12, 14), (12, 15), (13, 15), (13, 16), (14, 15), (14, 17), (14, 18), (15, 16), (15, 18), (17, 18), (17, 19), (17, 20), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[], 1, [31, 45], [[31, 32, 45]]⟩,
  ⟨[(0, 2)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 2, [4, 44], [[4, 5, 47], [44, 45, 47]]⟩,
  ⟨[(1, 3)], 1, [28, 30], [[28, 30, 31]]⟩,
  ⟨[], 1, [29, 39], [[29, 30, 39]]⟩,
  ⟨[(1, 4)], 2, [40, 46], [[39, 40, 43], [43, 44, 46]]⟩,
  ⟨[(2, 4)], 2, [3, 7], [[3, 4, 8], [7, 8, 46]]⟩,
  ⟨[(2, 5)], 1, [38, 42], [[38, 40, 42]]⟩,
  ⟨[(1, 6)], 1, [25, 27], [[25, 27, 29]]⟩,
  ⟨[(5, 6)], 2, [26, 35], [[26, 27, 34], [34, 35, 38]]⟩,
  ⟨[], 1, [33, 36], [[33, 35, 36]]⟩,
  ⟨[(7, 8)], 1, [21, 22], [[21, 22, 33]]⟩,
  ⟨[(6, 9)], 2, [20, 23], [[20, 21, 24], [23, 24, 26]]⟩,
  ⟨[(6, 9)], 1, [17, 18], [[17, 18, 22]]⟩,
  ⟨[(7, 9)], 2, [19, 41], [[18, 19, 37], [36, 37, 41]]⟩,
  ⟨[(1, 9)], 2, [13, 14], [[12, 13, 41], [12, 14, 42]]⟩,
  ⟨[(2, 9)], 2, [6, 9], [[6, 7, 10], [9, 10, 14]]⟩,
  ⟨[(1, 9), (2, 10)], 2, [11, 15], [[11, 13, 16], [15, 16, 19]]⟩,
  ⟨[(1, 4), (2, 4), (3, 4), (4, 9), (5, 10), (6, 7), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2263625, 297545, 143821385, 4681, 8777, 1116899913, 137, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [25], [], [], [17], [], [2], [], [], [], [2, 3], [], [0], [], [], [0, 1], [], [], [8], [], [9], [], [9, 10], [], [], [15], [], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [8, 11], [9, 10, 13], [0, 1, 4, 6, 7, 8, 11, 12], [0, 1, 4, 6, 7], [0, 1, 6], [0, 1, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14], [15, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16], [4], [2, 3, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25], [17, 18], [23, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0177


open D0177
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0177
namespace Bench.D0179
namespace D0179
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 16), (2, 18), (3, 4), (3, 14), (3, 16), (4, 5), (4, 14), (5, 6), (5, 14), (5, 15), (6, 7), (6, 15), (7, 8), (7, 13), (7, 15), (8, 9), (8, 13), (9, 10), (9, 12), (9, 13), (9, 17), (10, 11), (10, 17), (10, 19), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 15), (14, 15), (14, 16), (16, 17), (16, 18), (16, 19), (17, 19), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [25, 27, 37], [[25, 27, 37]]⟩,
  ⟨[(1, 2)], 1, [24, 29], [[24, 27, 29]]⟩,
  ⟨[], 1, [30, 44], [[29, 30, 44]]⟩,
  ⟨[(1, 3)], 2, [36, 43], [[36, 37, 41], [41, 43, 44]]⟩,
  ⟨[], 1, [42, 45], [[42, 43, 45]]⟩,
  ⟨[], 1, [46, 47], [[45, 46, 47]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 47]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(5, 6)], 2, [0, 4], [[4, 5, 46], [0, 2, 5]]⟩,
  ⟨[(1, 6), (5, 7)], 2, [28], [[28, 30, 31]]⟩,
  ⟨[(4, 6)], 2, [3, 7], [[7, 8, 42], [3, 4, 8]]⟩,
  ⟨[(3, 6)], 1, [34, 40], [[34, 36, 40]]⟩,
  ⟨[(3, 6)], 2, [6, 10], [[10, 11, 40], [6, 7, 11]]⟩,
  ⟨[], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[], 1, [12, 15], [[12, 13, 15]]⟩,
  ⟨[(3, 8)], 2, [16, 35], [[15, 16, 39], [34, 35, 39]]⟩,
  ⟨[(0, 8)], 2, [26, 38], [[25, 26, 33], [33, 35, 38]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 38]]⟩,
  ⟨[(8, 10)], 2, [19, 22], [[19, 20, 23], [22, 23, 26]]⟩,
  ⟨[(0, 9), (8, 10)], 2, [14, 17], [[17, 18, 21], [14, 16, 18]]⟩,
  ⟨[(0, 1), (1, 5), (2, 6), (3, 7), (4, 7), (5, 9), (6, 10), (7, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[38425161, 1200713, 1097, 70217, 137, 139088457, 17, 1095389769, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [18], [], [], [15], [], [], [12], [], [10], [], [9, 10], [], [], [1], [], [], [0, 1], [], [2], [], [], [2, 3], [], [], [26], [], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [27], [0, 1, 4], [7, 9, 10], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 23, 27], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 23, 24, 25, 26, 27], [25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22, 23, 24, 25, 26, 27], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0179


open D0179
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0179
namespace Bench.D0180
namespace D0180
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 17), (2, 19), (3, 4), (3, 17), (4, 5), (4, 14), (4, 17), (5, 6), (5, 14), (5, 15), (6, 7), (6, 15), (6, 16), (7, 8), (7, 16), (8, 9), (8, 16), (8, 18), (9, 10), (9, 18), (10, 11), (10, 12), (10, 13), (10, 18), (11, 13), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 18), (13, 14), (13, 17), (13, 19), (13, 20), (14, 15), (14, 17), (15, 16), (16, 18), (17, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [39, 40, 46], [[39, 40, 46]]⟩,
  ⟨[(1, 2)], 1, [41, 47], [[40, 41, 47]]⟩,
  ⟨[(2, 3)], 1, [31, 32], [[31, 32, 41]]⟩,
  ⟨[(0, 4)], 1, [38, 43], [[38, 39, 43]]⟩,
  ⟨[(3, 5)], 1, [27, 29], [[27, 29, 31]]⟩,
  ⟨[(4, 5)], 2, [28, 34], [[28, 29, 33], [33, 34, 38]]⟩,
  ⟨[(0, 6)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(2, 5)], 2, [0, 4], [[0, 2, 5], [4, 5, 47]]⟩,
  ⟨[(1, 5)], 2, [3, 7], [[3, 4, 8], [7, 8, 46]]⟩,
  ⟨[(3, 6)], 1, [12, 13], [[12, 13, 43]]⟩,
  ⟨[(3, 6)], 2, [6, 9], [[6, 7, 10], [9, 10, 13]]⟩,
  ⟨[(0, 7)], 1, [35, 42], [[34, 35, 42]]⟩,
  ⟨[(3, 7)], 2, [11, 16], [[15, 16, 42], [11, 12, 15]]⟩,
  ⟨[(3, 8)], 1, [36, 44], [[35, 36, 44]]⟩,
  ⟨[(3, 8)], 2, [14, 19], [[18, 19, 44], [14, 16, 18]]⟩,
  ⟨[(2, 8), (3, 9)], 2, [30, 45], [[28, 30, 37], [36, 37, 45]]⟩,
  ⟨[(8, 9)], 1, [25, 26], [[25, 26, 30]]⟩,
  ⟨[(8, 9)], 2, [22, 23], [[22, 24, 26], [23, 24, 45]]⟩,
  ⟨[(3, 9)], 2, [17, 20], [[20, 21, 23], [17, 19, 21]]⟩,
  ⟨[(0, 1), (1, 5), (2, 6), (3, 5), (4, 7), (5, 6), (6, 9), (7, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[307382857, 575818313, 4681, 68169, 543305, 137, 17975881, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [18], [], [], [16], [], [13], [], [], [13, 14], [], [11], [], [], [8], [], [], [1], [], [0, 1], [], [], [2], [], [], [], [2, 4], [23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6], [2, 4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 21, 22, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 24, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 26, 27], [10, 11], [13, 14, 15], [7, 8], [0, 1, 3], [16, 17], [18, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0180


open D0180
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0180
namespace Bench.D0182
namespace D0182
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 17), (1, 19), (1, 20), (2, 3), (2, 20), (3, 4), (3, 15), (3, 20), (4, 5), (4, 13), (4, 15), (5, 6), (5, 13), (6, 7), (6, 13), (6, 18), (7, 8), (7, 18), (8, 9), (8, 12), (8, 18), (9, 10), (9, 12), (9, 14), (9, 16), (10, 11), (10, 16), (11, 16), (11, 19), (12, 13), (12, 14), (12, 15), (12, 18), (13, 15), (13, 18), (14, 15), (14, 16), (14, 17), (15, 17), (15, 20), (16, 17), (16, 19), (17, 19), (17, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 5, 46], [[4, 5, 46]]⟩,
  ⟨[(0, 2)], 1, [6, 47], [[4, 6, 47]]⟩,
  ⟨[], 1, [42, 43], [[42, 43, 47]]⟩,
  ⟨[(0, 4)], 1, [44, 45], [[44, 45, 46]]⟩,
  ⟨[(3, 5)], 2, [39, 40], [[39, 41, 42], [40, 41, 44]]⟩,
  ⟨[(3, 5)], 1, [31, 32], [[31, 32, 45]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(1, 5)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(4, 5)], 1, [34, 35], [[34, 35, 39]]⟩,
  ⟨[(3, 6)], 2, [26, 28], [[27, 28, 40], [26, 27, 34]]⟩,
  ⟨[(1, 5)], 2, [25, 29], [[25, 28, 30], [29, 30, 31]]⟩,
  ⟨[(3, 6)], 1, [33, 37], [[33, 35, 37]]⟩,
  ⟨[], 1, [13, 14], [[13, 14, 37]]⟩,
  ⟨[(0, 7)], 2, [9, 11], [[9, 10, 14], [10, 11, 43]]⟩,
  ⟨[(2, 7)], 2, [3, 7], [[7, 8, 11], [3, 6, 8]]⟩,
  ⟨[(6, 8)], 1, [36, 38], [[33, 36, 38]]⟩,
  ⟨[(1, 9)], 2, [22, 24], [[23, 24, 36], [22, 23, 26]]⟩,
  ⟨[(1, 9)], 1, [18, 19], [[18, 19, 38]]⟩,
  ⟨[(1, 9)], 2, [17, 20], [[17, 19, 21], [20, 21, 24]]⟩,
  ⟨[(0, 9), (1, 10)], 2, [12, 15], [[15, 16, 18], [12, 13, 16]]⟩,
  ⟨[(0, 4), (1, 7), (2, 6), (3, 6), (4, 9), (5, 10), (6, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9605769, 8841, 139629193, 1161, 273846921, 17, 561801, 4, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [19], [], [], [9], [], [], [8, 9], [], [], [10], [], [1], [], [0, 1], [], [], [2], [], [], [2, 3], [], [6], [], [], [], [14], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 7], [6, 17], [0, 1, 2, 3, 4, 5, 7, 10, 12, 13], [2, 3, 5], [10, 12], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 17, 18], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 22, 25, 26], [8, 9, 11, 25, 26], [8, 9, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 22, 23, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27], [19, 27], [26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0182


open D0182
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0182
namespace Bench.D0188
namespace D0188
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 14), (1, 2), (1, 14), (1, 20), (2, 3), (2, 17), (2, 20), (3, 4), (3, 17), (3, 18), (4, 5), (4, 15), (4, 18), (5, 6), (5, 15), (6, 7), (6, 15), (6, 19), (7, 8), (7, 19), (8, 9), (8, 12), (8, 16), (8, 19), (9, 10), (9, 12), (9, 13), (10, 11), (10, 13), (11, 13), (11, 14), (12, 13), (12, 14), (12, 16), (12, 17), (12, 20), (13, 14), (14, 20), (15, 16), (15, 18), (15, 19), (16, 17), (16, 18), (16, 19), (17, 18), (17, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[], 1, [31, 38], [[31, 32, 38]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 38]]⟩,
  ⟨[], 1, [37, 39], [[34, 37, 39]]⟩,
  ⟨[(0, 3)], 2, [0, 5], [[4, 5, 39], [0, 2, 4]]⟩,
  ⟨[(2, 4)], 1, [27, 28], [[27, 28, 33]]⟩,
  ⟨[(1, 4)], 2, [26, 29], [[26, 28, 30], [29, 30, 31]]⟩,
  ⟨[(0, 5)], 1, [36, 47], [[36, 37, 47]]⟩,
  ⟨[(2, 5)], 2, [3, 7], [[7, 8, 47], [3, 5, 8]]⟩,
  ⟨[], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[], 1, [11, 46], [[10, 11, 46]]⟩,
  ⟨[(2, 7)], 2, [35, 44], [[43, 44, 46], [35, 36, 43]]⟩,
  ⟨[(1, 8)], 2, [22, 24], [[22, 23, 27], [23, 24, 35]]⟩,
  ⟨[], 1, [25, 45], [[24, 25, 45]]⟩,
  ⟨[(1, 8)], 2, [41, 42], [[40, 41, 44], [40, 42, 45]]⟩,
  ⟨[(2, 9)], 2, [9, 13], [[9, 11, 14], [13, 14, 41]]⟩,
  ⟨[(2, 9)], 1, [18, 19], [[18, 19, 42]]⟩,
  ⟨[(1, 9)], 2, [17, 20], [[17, 19, 21], [20, 21, 25]]⟩,
  ⟨[(1, 9), (2, 10)], 2, [12, 15], [[12, 13, 16], [15, 16, 18]]⟩,
  ⟨[(0, 3), (1, 5), (2, 6), (3, 8), (4, 9), (5, 10), (6, 10), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9605705, 273846857, 4, 8777, 17994313, 137, 2121, 561737, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [23], [], [], [], [17], [], [15], [], [], [], [5], [], [0], [], [0, 1], [], [], [2], [], [], [], [2, 3], [], [10], [], [], [19], [19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [10, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25], [22, 23], [0, 1, 2, 3, 4, 8, 9], [5, 6], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [2, 3, 9], [14, 15], [16, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0188


open D0188
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0188
noncomputable def D0031seed1_0 := weave 18 Bench.D0031.init Bench.D0138.init
noncomputable def D0031seed1_1 := weave 18 Bench.D0141.init Bench.D0177.init
noncomputable def D0031seed1_2 := weave 18 Bench.D0179.init Bench.D0180.init
noncomputable def D0031seed1_3 := weave 18 Bench.D0182.init Bench.D0188.init
noncomputable def D0031seed2_0 := weave 19 D0031seed1_0 D0031seed1_1
noncomputable def D0031seed2_1 := weave 19 D0031seed1_2 D0031seed1_3
noncomputable def D0031seed3_0 := weave 20 D0031seed2_0 D0031seed2_1
theorem D0031v0 : Verified Wide12x3.dims Wide12x3.wires D0031seed3_0 0 D0031seed3_0 := start _ _ _
theorem D0031ck8 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 8 D0031seed3_0 = true := by decide +kernel
theorem D0031v8 : Verified Wide12x3.dims Wide12x3.wires D0031seed3_0 8 (validMask Wide12x3.dims) := chunk_verified (n:=8) Wide12x3.good Wide12x3.perm D0031v0 D0031ck8
theorem D0031split3_0 : Full Wide12x2.dims Wide12x2.wires D0031seed2_0 8 ∧ Full Wide12x2.dims Wide12x2.wires D0031seed2_1 8 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0031v8
theorem D0031split2_0 : Full Wide12x1.dims Wide12x1.wires D0031seed1_0 8 ∧ Full Wide12x1.dims Wide12x1.wires D0031seed1_1 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0031split3_0.1
theorem D0031split2_1 : Full Wide12x1.dims Wide12x1.wires D0031seed1_2 8 ∧ Full Wide12x1.dims Wide12x1.wires D0031seed1_3 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0031split3_0.2
theorem D0031split1_0 : Full gs net Bench.D0031.init 8 ∧ Full gs net Bench.D0138.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0031split2_0.1
theorem D0031split1_1 : Full gs net Bench.D0141.init 8 ∧ Full gs net Bench.D0177.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0031split2_0.2
theorem D0031split1_2 : Full gs net Bench.D0179.init 8 ∧ Full gs net Bench.D0180.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0031split2_1.1
theorem D0031split1_3 : Full gs net Bench.D0182.init 8 ∧ Full gs net Bench.D0188.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0031split2_1.2
theorem Bench.D0031.result : Certified Bench.D0031.D0031.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0031.program_ok routing D0031split1_0.1
#print axioms Bench.D0031.result
theorem Bench.D0138.result : Certified Bench.D0138.D0138.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0138.program_ok routing D0031split1_0.2
#print axioms Bench.D0138.result
theorem Bench.D0141.result : Certified Bench.D0141.D0141.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0141.program_ok routing D0031split1_1.1
#print axioms Bench.D0141.result
theorem Bench.D0177.result : Certified Bench.D0177.D0177.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0177.program_ok routing D0031split1_1.2
#print axioms Bench.D0177.result
theorem Bench.D0179.result : Certified Bench.D0179.D0179.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0179.program_ok routing D0031split1_2.1
#print axioms Bench.D0179.result
theorem Bench.D0180.result : Certified Bench.D0180.D0180.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0180.program_ok routing D0031split1_2.2
#print axioms Bench.D0180.result
theorem Bench.D0182.result : Certified Bench.D0182.D0182.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0182.program_ok routing D0031split1_3.1
#print axioms Bench.D0182.result
theorem Bench.D0188.result : Certified Bench.D0188.D0188.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0188.program_ok routing D0031split1_3.2
#print axioms Bench.D0188.result
