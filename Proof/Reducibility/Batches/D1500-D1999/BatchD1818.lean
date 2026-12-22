import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D1818
namespace D1818
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 15), (1, 18), (2, 3), (2, 15), (3, 4), (3, 15), (3, 16), (4, 5), (4, 16), (5, 6), (5, 13), (5, 16), (5, 17), (6, 7), (6, 13), (7, 8), (7, 12), (7, 13), (8, 9), (8, 12), (8, 20), (9, 10), (9, 20), (10, 11), (10, 14), (10, 19), (10, 20), (11, 18), (11, 19), (12, 13), (12, 14), (12, 20), (13, 14), (13, 17), (14, 15), (14, 17), (14, 19), (14, 20), (15, 16), (15, 17), (15, 18), (15, 19), (16, 17), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 39, 43], [[38, 39, 43]]⟩,
  ⟨[(0, 2)], 1, [40, 45], [[38, 40, 45]]⟩,
  ⟨[(2, 3)], 1, [28, 29], [[28, 29, 40]]⟩,
  ⟨[(1, 4)], 1, [36, 37], [[36, 37, 39]]⟩,
  ⟨[(3, 5)], 1, [30, 41], [[28, 30, 41]]⟩,
  ⟨[(4, 5)], 2, [33, 35], [[33, 34, 36], [34, 35, 41]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 35]]⟩,
  ⟨[(4, 6)], 2, [22, 25], [[25, 26, 30], [22, 24, 26]]⟩,
  ⟨[(4, 6), (5, 7)], 2, [19, 21], [[19, 20, 23], [20, 21, 33]]⟩,
  ⟨[(3, 7)], 1, [14, 16], [[14, 16, 37]]⟩,
  ⟨[(3, 8)], 2, [13, 17], [[13, 14, 18], [17, 18, 21]]⟩,
  ⟨[(0, 7), (3, 8)], 2, [15, 42], [[42, 43, 46], [15, 16, 46]]⟩,
  ⟨[(2, 8)], 1, [44, 47], [[44, 45, 47]]⟩,
  ⟨[(1, 8)], 2, [27, 31], [[31, 32, 47], [27, 29, 32]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(1, 8)], 2, [0, 4], [[0, 2, 5], [4, 5, 44]]⟩,
  ⟨[(7, 9)], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(2, 9)], 2, [8, 9], [[9, 10, 42], [8, 10, 12]]⟩,
  ⟨[(7, 9)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(0, 8), (1, 9), (2, 10), (3, 7), (4, 10), (5, 8), (6, 7), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1190217, 18761, 306850121, 17, 1097, 67913, 4, 575285577, 17443145],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [5], [], [1], [], [0, 1], [], [], [3], [], [], [3, 4], [], [], [13], [], [], [13, 14], [], [16], [], [], [19], [], [], [], [18, 19], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [9], [13, 14, 17], [16, 18, 19, 20, 22, 23], [16, 20], [13, 14, 16, 17, 18, 19, 20, 21, 22, 23], [15], [0, 1, 2, 3, 4, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27], [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [25], [18, 19, 23], [0, 1, 2], [0, 1, 2, 3, 4, 11, 12], [5, 6], [0, 1, 2, 3, 4, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [3, 4, 12], [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1818


open D1818
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1818
namespace Bench.D1821
namespace D1821
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 15), (1, 17), (2, 3), (2, 13), (2, 15), (3, 4), (3, 13), (3, 20), (4, 5), (4, 20), (5, 6), (5, 12), (5, 20), (6, 7), (6, 12), (6, 16), (7, 8), (7, 16), (8, 9), (8, 14), (8, 16), (9, 10), (9, 14), (9, 19), (10, 11), (10, 18), (10, 19), (11, 17), (11, 18), (12, 13), (12, 16), (12, 20), (13, 15), (13, 16), (13, 20), (14, 15), (14, 16), (14, 19), (15, 16), (15, 17), (15, 18), (15, 19), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [26, 27, 41], [[26, 27, 41]]⟩,
  ⟨[(1, 2)], 1, [25, 30], [[25, 27, 30]]⟩,
  ⟨[(1, 3)], 1, [39, 45], [[39, 41, 45]]⟩,
  ⟨[(1, 3)], 2, [29, 44], [[29, 30, 47], [44, 45, 47]]⟩,
  ⟨[], 1, [43, 46], [[43, 44, 46]]⟩,
  ⟨[(4, 5)], 1, [4, 5], [[4, 5, 43]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(4, 6)], 2, [32], [[31, 32, 46]]⟩,
  ⟨[(3, 5)], 2, [28], [[28, 29, 32]]⟩,
  ⟨[(1, 5)], 1, [40, 42], [[39, 40, 42]]⟩,
  ⟨[(0, 6)], 2, [22, 24], [[22, 23, 26], [23, 24, 40]]⟩,
  ⟨[(3, 6)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(0, 6)], 2, [7, 37], [[36, 37, 42], [7, 8, 36]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 37]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 34]]⟩,
  ⟨[(3, 8)], 2, [17, 20], [[17, 19, 21], [20, 21, 24]]⟩,
  ⟨[(7, 9)], 1, [35, 38], [[33, 35, 38]]⟩,
  ⟨[(6, 9)], 2, [6, 11], [[10, 11, 38], [6, 7, 10]]⟩,
  ⟨[(3, 9), (6, 10)], 2, [14, 16], [[14, 15, 18], [15, 16, 35]]⟩,
  ⟨[(6, 9)], 2, [9, 12], [[9, 11, 13], [12, 13, 16]]⟩,
  ⟨[(0, 4), (1, 4), (2, 3), (3, 9), (4, 10), (5, 6), (6, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37449, 137, 9589321, 17, 545353, 4, 575820361, 139612745, 2121],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [20], [], [], [13], [], [5], [], [], [0], [], [], [0, 1], [], [2], [], [], [7], [], [], [7, 8], [], [14], [], [], [], [26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27], [17], [0, 1, 3, 4, 5, 6], [2, 9], [0, 1, 3], [12, 13], [0, 1, 2, 3, 4, 5, 6, 9, 10], [4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16], [7, 8, 15], [14, 27], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13], [20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 25, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27], [23, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1821


open D1821
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1821
namespace Bench.D1859
namespace D1859
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 14), (1, 15), (1, 20), (2, 3), (2, 15), (3, 4), (3, 15), (3, 16), (4, 5), (4, 16), (4, 18), (5, 6), (5, 18), (6, 7), (6, 12), (6, 18), (7, 8), (7, 12), (8, 9), (8, 12), (8, 17), (9, 10), (9, 13), (9, 17), (10, 11), (10, 13), (11, 13), (11, 20), (12, 17), (12, 18), (12, 19), (13, 14), (13, 16), (13, 17), (13, 19), (13, 20), (14, 15), (14, 16), (14, 20), (15, 16), (16, 18), (16, 19), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 5, 40], [[4, 5, 40]]⟩,
  ⟨[], 1, [41, 43], [[40, 41, 43]]⟩,
  ⟨[(2, 3)], 1, [35, 36], [[35, 36, 41]]⟩,
  ⟨[(0, 4)], 2, [6, 39], [[35, 39, 42], [4, 6, 42]]⟩,
  ⟨[(0, 4)], 1, [38, 45], [[36, 38, 45]]⟩,
  ⟨[], 1, [44, 47], [[44, 45, 47]]⟩,
  ⟨[(2, 6)], 1, [10, 11], [[10, 11, 43]]⟩,
  ⟨[(5, 6)], 2, [9, 14], [[13, 14, 44], [9, 11, 13]]⟩,
  ⟨[(2, 7)], 1, [33, 34], [[33, 34, 47]]⟩,
  ⟨[(4, 7)], 2, [32, 37], [[37, 38, 46], [32, 34, 46]]⟩,
  ⟨[(0, 8)], 1, [30, 31], [[30, 31, 39]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(3, 8)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(0, 8)], 1, [26, 27], [[26, 27, 37]]⟩,
  ⟨[(7, 8)], 2, [22, 23], [[22, 24, 27], [23, 24, 32]]⟩,
  ⟨[(3, 8), (7, 9)], 2, [25, 28], [[25, 26, 29], [28, 29, 30]]⟩,
  ⟨[(4, 9)], 1, [18, 19], [[18, 19, 33]]⟩,
  ⟨[(2, 9)], 2, [12, 15], [[15, 16, 19], [12, 14, 16]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [17, 20], [[17, 18, 21], [20, 21, 23]]⟩,
  ⟨[(1, 9), (5, 10)], 2, [3, 7], [[3, 5, 8], [7, 8, 10]]⟩,
  ⟨[(1, 9), (2, 10), (3, 6), (4, 10), (5, 7), (6, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[299657, 72520329, 17, 33, 2185, 17994377, 17033, 17180168841, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [12], [], [0], [], [0, 1], [], [], [19], [], [], [5], [], [], [4, 5], [], [2], [], [2, 3], [], [], [], [9], [], [7], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 10], [4, 5, 6], [], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27], [2, 3, 4, 5, 6, 9, 10, 11, 15, 16, 17, 18, 19, 21, 22], [9, 11], [2, 3, 9, 10, 11, 15, 16], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [27], [0, 1, 20, 26, 27], [12, 24], [0, 1, 20], [18, 19], [4, 5, 6, 17, 18, 19, 21], [2, 3, 10, 16], [4, 5, 6, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1859


open D1859
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1859
namespace Bench.D1865
namespace D1865
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 14), (1, 18), (2, 3), (2, 14), (2, 15), (3, 4), (3, 15), (4, 5), (4, 13), (4, 15), (5, 6), (5, 13), (5, 16), (6, 7), (6, 16), (6, 20), (7, 8), (7, 20), (8, 9), (8, 19), (8, 20), (9, 10), (9, 17), (9, 19), (10, 11), (10, 17), (11, 17), (11, 18), (12, 13), (12, 15), (12, 16), (12, 19), (12, 20), (13, 15), (13, 16), (14, 15), (14, 17), (14, 18), (15, 17), (15, 19), (16, 20), (17, 18), (17, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 36, 47], [[35, 36, 47]]⟩,
  ⟨[(1, 2)], 1, [34, 44], [[34, 36, 44]]⟩,
  ⟨[(2, 3)], 1, [32, 38], [[32, 34, 38]]⟩,
  ⟨[(0, 4)], 2, [37, 43], [[33, 35, 43], [32, 33, 37]]⟩,
  ⟨[(0, 4)], 1, [15, 16], [[15, 16, 38]]⟩,
  ⟨[(3, 5)], 2, [11, 13], [[11, 12, 15], [12, 13, 37]]⟩,
  ⟨[(0, 5)], 1, [42, 46], [[42, 43, 46]]⟩,
  ⟨[(5, 6)], 1, [39, 40], [[39, 40, 42]]⟩,
  ⟨[(0, 7)], 1, [9, 10], [[9, 10, 13]]⟩,
  ⟨[(6, 7)], 2, [6, 7], [[7, 8, 39], [6, 8, 10]]⟩,
  ⟨[(2, 7), (3, 8)], 2, [14, 19], [[18, 19, 44], [14, 16, 18]]⟩,
  ⟨[(3, 8)], 1, [3, 4], [[3, 4, 7]]⟩,
  ⟨[(0, 8)], 2, [5, 45], [[40, 41, 45], [4, 5, 41]]⟩,
  ⟨[(8, 9)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(8, 9)], 2, [30], [[30, 31, 45]]⟩,
  ⟨[(1, 9)], 1, [23, 24], [[23, 24, 47]]⟩,
  ⟨[(5, 10)], 2, [22, 26], [[22, 23, 27], [26, 27, 46]]⟩,
  ⟨[(1, 9)], 2, [25, 28], [[25, 26, 29], [28, 29, 30]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [17, 20], [[17, 19, 21], [20, 21, 24]]⟩,
  ⟨[(0, 8), (1, 8), (3, 6), (5, 7), (6, 9), (7, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4294971977, 4681, 17, 265, 68169, 72501833, 4, 9587273, 543305],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [9], [], [12], [], [], [16], [], [], [16, 17], [], [20], [], [], [14], [], [], [0], [], [], [0, 1], [], [], [4], [], [2], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [16, 17, 21, 24], [20, 22, 25], [0, 1, 6, 13, 14, 20, 22, 25, 26, 27], [13, 14, 20, 22, 25, 26], [16, 17, 21], [20, 22], [12, 15], [0, 1, 4, 5, 6, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [9, 11], [0, 1, 4, 5, 6, 13, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 6, 13, 14, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27], [13, 14], [0, 1, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [4, 5], [0, 1, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1865


open D1865
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1865
namespace Bench.D1866
namespace D1866
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 17), (1, 20), (2, 3), (2, 16), (2, 17), (3, 4), (3, 16), (4, 5), (4, 14), (4, 16), (5, 6), (5, 14), (6, 7), (6, 14), (6, 19), (7, 8), (7, 12), (7, 19), (8, 9), (8, 12), (8, 13), (9, 10), (9, 13), (9, 15), (10, 11), (10, 15), (11, 15), (11, 20), (12, 13), (12, 18), (12, 19), (13, 15), (13, 16), (13, 18), (14, 16), (14, 18), (14, 19), (15, 16), (15, 17), (15, 20), (16, 17), (16, 18), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 43], [[30, 31, 43]]⟩,
  ⟨[], 1, [42, 46], [[42, 43, 46]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 46], [0, 2, 5]]⟩,
  ⟨[], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(0, 3)], 2, [7, 41], [[7, 8, 44], [41, 42, 44]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 41]]⟩,
  ⟨[(4, 5)], 1, [26, 27], [[26, 27, 35]]⟩,
  ⟨[(1, 5)], 2, [25, 28], [[25, 27, 29], [28, 29, 30]]⟩,
  ⟨[(4, 6)], 1, [37, 45], [[36, 37, 45]]⟩,
  ⟨[(6, 7)], 1, [32, 33], [[32, 33, 37]]⟩,
  ⟨[(1, 8)], 2, [22, 23], [[22, 24, 26], [23, 24, 32]]⟩,
  ⟨[(6, 8)], 1, [38, 39], [[38, 39, 45]]⟩,
  ⟨[(1, 8)], 2, [34, 40], [[39, 40, 47], [33, 34, 47]]⟩,
  ⟨[(6, 9)], 2, [19, 21], [[20, 21, 34], [19, 20, 23]]⟩,
  ⟨[(1, 9)], 1, [12, 13], [[12, 13, 38]]⟩,
  ⟨[(3, 9)], 2, [6, 9], [[6, 7, 10], [9, 10, 13]]⟩,
  ⟨[(1, 9), (6, 10)], 2, [16, 17], [[17, 18, 40], [16, 18, 21]]⟩,
  ⟨[(3, 9)], 2, [11, 14], [[14, 15, 17], [11, 12, 15]]⟩,
  ⟨[(0, 2), (1, 2), (3, 6), (4, 9), (5, 10), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1133129, 17386057, 4681, 139020873, 137, 17, 8591067721, 281161, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [24], [], [], [22], [], [4], [], [], [4, 5], [], [1], [], [0, 1], [], [], [], [3], [], [8], [], [], [12], [], [], [16], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [8, 13], [], [3, 7], [12, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15], [8, 13, 14], [4, 5, 6], [0, 1, 2, 3, 7, 9, 10], [0, 1, 2], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25], [20, 22], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11], [23, 24], [3, 7, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1866


open D1866
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1866
namespace Bench.D1867
namespace D1867
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 17), (1, 20), (2, 3), (2, 13), (2, 17), (3, 4), (3, 13), (4, 5), (4, 13), (4, 16), (5, 6), (5, 16), (6, 7), (6, 14), (6, 16), (7, 8), (7, 14), (8, 9), (8, 12), (8, 14), (9, 10), (9, 12), (9, 15), (9, 19), (10, 11), (10, 15), (11, 15), (11, 20), (12, 14), (12, 18), (12, 19), (13, 15), (13, 16), (13, 17), (13, 18), (13, 19), (14, 16), (14, 18), (15, 17), (15, 19), (15, 20), (16, 18), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 47], [[33, 34, 47]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 47]]⟩,
  ⟨[], 1, [35, 43], [[35, 39, 43]]⟩,
  ⟨[(1, 3)], 2, [25, 26], [[25, 27, 34], [26, 27, 43]]⟩,
  ⟨[(1, 4)], 1, [37, 42], [[35, 37, 42]]⟩,
  ⟨[(1, 5)], 1, [24, 29], [[24, 26, 29]]⟩,
  ⟨[(1, 6)], 1, [44, 46], [[42, 44, 46]]⟩,
  ⟨[(1, 7)], 2, [28, 31], [[28, 29, 30], [30, 31, 44]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(1, 6)], 2, [0, 4], [[0, 2, 5], [4, 5, 46]]⟩,
  ⟨[(4, 6)], 2, [3, 7], [[3, 4, 8], [7, 8, 37]]⟩,
  ⟨[(0, 7)], 1, [32, 41], [[32, 33, 41]]⟩,
  ⟨[(2, 7)], 2, [36, 40], [[40, 41, 45], [36, 38, 45]]⟩,
  ⟨[(2, 7), (3, 8)], 2, [21, 23], [[21, 22, 25], [22, 23, 32]]⟩,
  ⟨[], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[(3, 8)], 2, [16, 18], [[16, 17, 20], [17, 18, 40]]⟩,
  ⟨[(0, 9)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(2, 9)], 2, [9, 13], [[9, 10, 12], [12, 13, 36]]⟩,
  ⟨[(0, 9)], 2, [11, 14], [[11, 13, 15], [14, 15, 18]]⟩,
  ⟨[(0, 4), (1, 6), (3, 4), (4, 9), (5, 10), (6, 8), (7, 9), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4803145, 137, 150089, 69814857, 8777, 17, 8594737737, 136923721, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [15], [], [], [13], [], [4], [], [2, 4], [], [], [0], [], [], [0, 1], [], [5], [], [], [5, 7], [], [8], [], [], [], [21], [18, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 7, 9], [], [8, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 23, 24, 25, 26, 27], [2, 3, 4], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 23, 26, 27], [0, 1, 6], [5, 7, 9, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 22, 23, 24, 25, 26, 27], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 22, 23, 24, 25, 26, 27], [0, 1, 5, 6, 7, 9, 10, 12], [15, 16], [8, 23, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1867


open D1867
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1867
namespace Bench.D1872
namespace D1872
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 12), (2, 18), (3, 4), (3, 12), (4, 5), (4, 12), (4, 13), (5, 6), (5, 13), (6, 7), (6, 13), (6, 15), (7, 8), (7, 15), (7, 17), (8, 9), (8, 17), (8, 19), (9, 10), (9, 19), (10, 11), (10, 14), (10, 19), (11, 14), (11, 20), (12, 13), (12, 14), (12, 18), (13, 14), (13, 15), (13, 16), (14, 16), (14, 18), (14, 19), (14, 20), (15, 16), (15, 17), (16, 17), (16, 19), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 37, 42], [[36, 37, 42]]⟩,
  ⟨[], 1, [43, 44], [[42, 43, 44]]⟩,
  ⟨[(1, 3)], 1, [35, 38], [[35, 37, 38]]⟩,
  ⟨[(1, 3)], 2, [40, 46], [[38, 40, 45], [44, 45, 46]]⟩,
  ⟨[(3, 4)], 1, [28, 29], [[28, 29, 40]]⟩,
  ⟨[(4, 5)], 1, [27, 30], [[27, 28, 30]]⟩,
  ⟨[], 1, [31, 41], [[30, 31, 41]]⟩,
  ⟨[], 1, [39, 47], [[39, 41, 47]]⟩,
  ⟨[(1, 8)], 2, [32, 34], [[32, 33, 35], [33, 34, 39]]⟩,
  ⟨[(4, 8)], 1, [25, 26], [[25, 26, 29]]⟩,
  ⟨[(3, 8)], 2, [22, 23], [[22, 24, 26], [23, 24, 46]]⟩,
  ⟨[(6, 9)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(1, 8)], 2, [0, 4], [[4, 5, 47], [0, 2, 5]]⟩,
  ⟨[(2, 8), (6, 9)], 2, [19, 20], [[19, 21, 23], [20, 21, 43]]⟩,
  ⟨[(4, 8), (6, 9)], 2, [3, 7], [[7, 8, 34], [3, 4, 8]]⟩,
  ⟨[(0, 8), (6, 9)], 2, [16, 17], [[17, 18, 36], [16, 18, 20]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 17]]⟩,
  ⟨[(7, 9)], 2, [11, 12], [[12, 13, 32], [11, 13, 15]]⟩,
  ⟨[(6, 9)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(0, 2), (1, 2), (2, 9), (3, 10), (4, 6), (5, 7), (6, 8), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 8777, 306793033, 281161, 137438962249, 2181705, 17, 17386057, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [12], [], [], [8], [], [1], [], [0, 1], [], [], [3], [], [3, 4], [], [], [6], [], [], [9], [], [], [14], [], [], [14, 16], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2], [0, 1, 2, 3, 4, 5, 6, 9, 10, 14, 15, 16, 17, 22, 23, 24, 25, 26, 27], [7, 8], [3, 4, 5, 6, 9, 10, 14, 15, 16, 22, 23, 24, 25, 26, 27], [3, 4, 5], [], [3, 4, 5, 6, 9, 10, 14, 15, 16, 22, 23, 24, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27], [14, 16, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27], [3, 4, 5, 27], [6, 10], [3, 4, 5, 6, 10, 26, 27], [3, 4, 5, 6, 9, 10, 15, 24, 26, 27], [9, 15], [11, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1872


open D1872
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1872
namespace Bench.D1873
namespace D1873
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 15), (1, 2), (1, 15), (1, 19), (2, 3), (2, 19), (2, 20), (3, 4), (3, 20), (4, 5), (4, 17), (4, 20), (5, 6), (5, 17), (5, 18), (6, 7), (6, 14), (6, 18), (7, 8), (7, 14), (7, 16), (8, 9), (8, 16), (9, 10), (9, 12), (9, 16), (10, 11), (10, 12), (11, 12), (11, 15), (12, 15), (12, 16), (12, 19), (13, 14), (13, 16), (13, 17), (13, 18), (13, 19), (14, 16), (14, 18), (15, 19), (16, 19), (17, 18), (17, 19), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 39, 43], [[36, 39, 43]]⟩,
  ⟨[(1, 2)], 1, [37, 45], [[37, 39, 45]]⟩,
  ⟨[(0, 3)], 1, [35, 40], [[35, 36, 40]]⟩,
  ⟨[(2, 4)], 2, [41, 44], [[35, 38, 41], [37, 38, 44]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 44]]⟩,
  ⟨[(4, 5)], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(0, 5)], 2, [13, 47], [[45, 46, 47], [12, 13, 46]]⟩,
  ⟨[(3, 5), (4, 6)], 2, [14, 18], [[18, 19, 41], [14, 16, 19]]⟩,
  ⟨[(4, 6)], 1, [7, 8], [[7, 8, 47]]⟩,
  ⟨[(3, 6)], 2, [6, 9], [[6, 8, 10], [9, 10, 13]]⟩,
  ⟨[(2, 6), (4, 7)], 2, [17, 22], [[17, 18, 21], [21, 22, 40]]⟩,
  ⟨[(3, 7)], 1, [3, 5], [[3, 5, 7]]⟩,
  ⟨[(1, 8)], 1, [33, 34], [[33, 34, 43]]⟩,
  ⟨[(1, 8)], 2, [4, 32], [[4, 5, 42], [32, 34, 42]]⟩,
  ⟨[(8, 9)], 1, [0, 2], [[0, 2, 4]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(8, 9)], 2, [30], [[30, 31, 32]]⟩,
  ⟨[(1, 9)], 1, [26, 27], [[26, 27, 33]]⟩,
  ⟨[(3, 9)], 2, [20, 23], [[20, 22, 24], [23, 24, 27]]⟩,
  ⟨[(1, 9), (3, 10)], 2, [25, 28], [[28, 29, 30], [25, 26, 29]]⟩,
  ⟨[(0, 8), (1, 7), (3, 4), (4, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[76696137, 34360019529, 281161, 4, 4344393, 4681, 68169, 33, 265],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [7], [], [], [11], [], [], [14], [], [], [14, 15], [], [21], [], [], [], [18], [], [12], [], [], [2], [], [], [2, 3], [], [1], [0, 1], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4], [2, 3, 4, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [12, 13, 25], [17, 18, 21, 22, 23, 24], [17, 18, 23], [11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26], [12, 13], [17, 18], [7, 8], [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [21, 22], [11, 14, 15, 16, 19, 20], [14, 15, 20], [11, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1873


open D1873
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1873
noncomputable def D1818seed1_0 := weave 18 Bench.D1818.init Bench.D1821.init
noncomputable def D1818seed1_1 := weave 18 Bench.D1859.init Bench.D1865.init
noncomputable def D1818seed1_2 := weave 18 Bench.D1866.init Bench.D1867.init
noncomputable def D1818seed1_3 := weave 18 Bench.D1872.init Bench.D1873.init
noncomputable def D1818seed2_0 := weave 19 D1818seed1_0 D1818seed1_1
noncomputable def D1818seed2_1 := weave 19 D1818seed1_2 D1818seed1_3
noncomputable def D1818seed3_0 := weave 20 D1818seed2_0 D1818seed2_1
theorem D1818v0 : Verified Wide12x3.dims Wide12x3.wires D1818seed3_0 0 D1818seed3_0 := start _ _ _
theorem D1818ck9 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 9 D1818seed3_0 = true := by decide +kernel
theorem D1818v9 : Verified Wide12x3.dims Wide12x3.wires D1818seed3_0 9 (validMask Wide12x3.dims) := chunk_verified (n:=9) Wide12x3.good Wide12x3.perm D1818v0 D1818ck9
theorem D1818split3_0 : Full Wide12x2.dims Wide12x2.wires D1818seed2_0 9 ∧ Full Wide12x2.dims Wide12x2.wires D1818seed2_1 9 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D1818v9
theorem D1818split2_0 : Full Wide12x1.dims Wide12x1.wires D1818seed1_0 9 ∧ Full Wide12x1.dims Wide12x1.wires D1818seed1_1 9 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1818split3_0.1
theorem D1818split2_1 : Full Wide12x1.dims Wide12x1.wires D1818seed1_2 9 ∧ Full Wide12x1.dims Wide12x1.wires D1818seed1_3 9 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1818split3_0.2
theorem D1818split1_0 : Full gs net Bench.D1818.init 9 ∧ Full gs net Bench.D1821.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1818split2_0.1
theorem D1818split1_1 : Full gs net Bench.D1859.init 9 ∧ Full gs net Bench.D1865.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1818split2_0.2
theorem D1818split1_2 : Full gs net Bench.D1866.init 9 ∧ Full gs net Bench.D1867.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1818split2_1.1
theorem D1818split1_3 : Full gs net Bench.D1872.init 9 ∧ Full gs net Bench.D1873.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1818split2_1.2
theorem Bench.D1818.result : Certified Bench.D1818.D1818.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1818.program_ok routing D1818split1_0.1
#print axioms Bench.D1818.result
theorem Bench.D1821.result : Certified Bench.D1821.D1821.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1821.program_ok routing D1818split1_0.2
#print axioms Bench.D1821.result
theorem Bench.D1859.result : Certified Bench.D1859.D1859.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1859.program_ok routing D1818split1_1.1
#print axioms Bench.D1859.result
theorem Bench.D1865.result : Certified Bench.D1865.D1865.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1865.program_ok routing D1818split1_1.2
#print axioms Bench.D1865.result
theorem Bench.D1866.result : Certified Bench.D1866.D1866.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1866.program_ok routing D1818split1_2.1
#print axioms Bench.D1866.result
theorem Bench.D1867.result : Certified Bench.D1867.D1867.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1867.program_ok routing D1818split1_2.2
#print axioms Bench.D1867.result
theorem Bench.D1872.result : Certified Bench.D1872.D1872.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1872.program_ok routing D1818split1_3.1
#print axioms Bench.D1872.result
theorem Bench.D1873.result : Certified Bench.D1873.D1873.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1873.program_ok routing D1818split1_3.2
#print axioms Bench.D1873.result
