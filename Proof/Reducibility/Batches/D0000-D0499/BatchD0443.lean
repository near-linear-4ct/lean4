import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0443
namespace D0443
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 15), (1, 20), (2, 3), (2, 15), (2, 16), (3, 4), (3, 16), (4, 5), (4, 14), (4, 16), (5, 6), (5, 14), (6, 7), (6, 14), (6, 19), (7, 8), (7, 18), (7, 19), (8, 9), (8, 13), (8, 18), (9, 10), (9, 13), (9, 17), (10, 11), (10, 17), (11, 17), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (13, 17), (13, 18), (14, 16), (14, 19), (15, 16), (15, 17), (15, 20), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 4, 7], [[3, 4, 7]]⟩,
  ⟨[], 1, [8, 43], [[7, 8, 43]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 43]]⟩,
  ⟨[(3, 4)], 1, [36, 44], [[34, 36, 44]]⟩,
  ⟨[(1, 4)], 2, [5, 46], [[4, 5, 45], [44, 45, 46]]⟩,
  ⟨[(4, 5)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(4, 5)], 2, [30], [[30, 31, 46]]⟩,
  ⟨[(1, 5)], 1, [32, 39], [[32, 36, 39]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 39]]⟩,
  ⟨[(6, 7)], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[(5, 7)], 2, [24, 37], [[23, 24, 40], [32, 37, 40]]⟩,
  ⟨[(1, 7), (6, 8)], 2, [25, 28], [[25, 27, 29], [28, 29, 30]]⟩,
  ⟨[(6, 8)], 1, [38, 47], [[37, 38, 47]]⟩,
  ⟨[(3, 9)], 2, [41, 42], [[33, 35, 41], [33, 38, 42]]⟩,
  ⟨[(1, 8), (3, 9)], 2, [19, 21], [[20, 21, 47], [19, 20, 24]]⟩,
  ⟨[(3, 8)], 2, [16, 17], [[17, 18, 42], [16, 18, 21]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 17]]⟩,
  ⟨[(1, 9)], 2, [11, 13], [[11, 12, 15], [12, 13, 41]]⟩,
  ⟨[(2, 9)], 2, [6, 9], [[9, 10, 13], [6, 8, 10]]⟩,
  ⟨[(0, 4), (1, 4), (2, 9), (3, 10), (4, 9), (5, 9), (6, 8), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4303964745, 8997449, 4681, 17, 265, 139020873, 1133129, 281161, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [21], [], [27], [], [], [1], [], [], [0, 1], [], [2], [], [2, 4], [], [], [], [6], [], [], [8], [], [16], [], [], [12], [12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27], [], [2, 4, 5, 6, 7, 8, 10, 11, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15], [16, 17, 18], [8, 14, 15], [6, 7, 8, 11, 14, 15], [16, 17], [8, 14], [0, 1, 3], [2, 4, 5], [26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 24, 25, 26, 27], [21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27], [6, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0443


open D0443
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0443
namespace Bench.D0523
namespace D0523
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 16), (1, 2), (1, 15), (1, 16), (2, 3), (2, 15), (3, 4), (3, 15), (3, 18), (4, 5), (4, 14), (4, 18), (5, 6), (5, 14), (6, 7), (6, 12), (6, 14), (7, 8), (7, 12), (8, 9), (8, 12), (8, 13), (9, 10), (9, 13), (10, 11), (10, 13), (10, 17), (10, 19), (11, 16), (11, 19), (11, 21), (12, 13), (12, 14), (12, 17), (13, 17), (14, 17), (14, 18), (14, 20), (15, 16), (15, 18), (16, 18), (16, 21), (17, 19), (17, 20), (18, 20), (18, 21), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [48, 49, 50], [[48, 49, 50]]⟩,
  ⟨[], 1, [46, 47], [[46, 47, 50]]⟩,
  ⟨[(1, 3)], 1, [31, 32], [[31, 32, 49]]⟩,
  ⟨[(1, 3)], 2, [30, 42], [[42, 43, 47], [30, 32, 43]]⟩,
  ⟨[(0, 4)], 1, [44, 45], [[44, 45, 48]]⟩,
  ⟨[(1, 5)], 2, [26, 28], [[26, 29, 31], [28, 29, 44]]⟩,
  ⟨[(1, 4), (2, 5)], 2, [37, 38], [[38, 39, 46], [37, 39, 45]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 38]]⟩,
  ⟨[(0, 6)], 1, [40, 41], [[40, 41, 42]]⟩,
  ⟨[(0, 6)], 2, [8, 9], [[8, 10, 13], [9, 10, 41]]⟩,
  ⟨[(3, 7)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(0, 6)], 2, [0, 4], [[4, 5, 40], [0, 2, 5]]⟩,
  ⟨[(3, 6)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(5, 7)], 1, [11, 15], [[11, 12, 15]]⟩,
  ⟨[], 1, [14, 18], [[14, 15, 18]]⟩,
  ⟨[(4, 8)], 2, [17, 35], [[17, 18, 34], [34, 35, 37]]⟩,
  ⟨[(2, 8)], 2, [27, 33], [[27, 28, 36], [33, 35, 36]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 33]]⟩,
  ⟨[(8, 9)], 2, [21, 24], [[21, 23, 25], [24, 25, 27]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [16, 19], [[19, 20, 22], [16, 17, 20]]⟩,
  ⟨[(0, 3), (1, 6), (2, 5), (4, 7), (5, 7), (6, 9), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[149833, 8997193, 4425, 17, 4, 287918409, 1097, 556353865, 549755818313, 4381559113],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [14], [], [12], [], [11, 12], [], [], [], [16], [], [10], [], [], [9, 10], [], [1], [], [0, 1], [], [], [2], [], [2, 3], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [22], [], [0, 1, 4], [7, 9, 10], [0, 1, 2, 3, 4, 5, 6], [2, 3, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [16, 19], [], [13, 14], [11, 12, 17], [11, 12, 13, 14, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29], [23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 21], [16, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 19, 20, 21, 22, 23, 24, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 21, 23, 24], [22, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 21, 22, 23, 24, 27, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0523


open D0523
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0523
namespace Bench.D0524
namespace D0524
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 16), (3, 4), (3, 14), (3, 16), (4, 5), (4, 14), (5, 6), (5, 13), (5, 14), (6, 7), (6, 13), (7, 8), (7, 12), (7, 13), (7, 19), (8, 9), (8, 19), (8, 21), (9, 10), (9, 20), (9, 21), (10, 11), (10, 20), (11, 15), (11, 18), (11, 20), (12, 13), (12, 14), (12, 15), (12, 17), (12, 19), (13, 14), (14, 15), (14, 16), (15, 16), (15, 17), (15, 18), (15, 20), (16, 18), (17, 19), (17, 20), (17, 21), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [19, 20, 33], [[19, 20, 33]]⟩,
  ⟨[(0, 2)], 1, [21, 37], [[19, 21, 37]]⟩,
  ⟨[], 1, [36, 46], [[36, 37, 46]]⟩,
  ⟨[(3, 4)], 1, [35, 42], [[35, 36, 42]]⟩,
  ⟨[(0, 5)], 2, [38, 39], [[34, 35, 39], [33, 34, 38]]⟩,
  ⟨[(3, 5)], 1, [48, 49], [[46, 48, 49]]⟩,
  ⟨[(0, 6)], 2, [44, 50], [[42, 44, 47], [47, 48, 50]]⟩,
  ⟨[(3, 6)], 1, [40, 41], [[39, 40, 41]]⟩,
  ⟨[], 1, [43, 45], [[41, 43, 45]]⟩,
  ⟨[(7, 8)], 1, [30, 31], [[30, 31, 43]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(7, 8)], 2, [0, 4], [[0, 2, 5], [4, 5, 45]]⟩,
  ⟨[(5, 8), (7, 9)], 2, [32], [[30, 32, 44]]⟩,
  ⟨[(0, 8)], 1, [23, 24], [[23, 24, 49]]⟩,
  ⟨[(3, 8)], 2, [22, 26], [[26, 27, 50], [22, 24, 27]]⟩,
  ⟨[(2, 8), (3, 9)], 2, [18], [[18, 21, 23]]⟩,
  ⟨[(0, 7), (3, 8)], 2, [25, 28], [[28, 29, 32], [25, 26, 29]]⟩,
  ⟨[(0, 8)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(6, 8)], 2, [6, 9], [[9, 10, 40], [6, 7, 10]]⟩,
  ⟨[(1, 9)], 1, [16, 17], [[16, 17, 20]]⟩,
  ⟨[(4, 9)], 2, [13, 15], [[13, 14, 17], [14, 15, 38]]⟩,
  ⟨[(1, 9)], 2, [8, 11], [[11, 12, 15], [8, 9, 12]]⟩,
  ⟨[(0, 5), (1, 6), (2, 8), (3, 9), (4, 10), (5, 6), (6, 10), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[600393, 18761, 585, 1380264265, 17, 68720077129, 4, 2173257, 71641417, 17115465],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [15], [], [7], [], [], [6, 7], [], [1], [], [], [0, 1], [], [2], [], [], [2, 4], [], [], [10], [], [], [], [12], [], [9], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [8, 9], [2, 4, 29], [0, 1, 2, 3, 4, 25, 29], [8, 9, 10, 11, 12, 13, 14, 21, 22, 23, 26, 27, 28], [], [28], [0, 1, 3], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 21, 22, 23, 24, 25, 26, 27, 28, 29], [5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [8, 9, 10, 11, 12, 13, 14, 21, 22, 23, 27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [8, 9, 14], [15, 16], [27, 28], [10, 11, 12, 13, 22, 23, 27, 28], [10, 13, 23, 27, 28], [10, 13], [11, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0524


open D0524
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0524
namespace Bench.D0525
namespace D0525
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 19), (1, 20), (1, 21), (2, 3), (2, 20), (3, 4), (3, 14), (3, 20), (4, 5), (4, 13), (4, 14), (5, 6), (5, 13), (5, 16), (5, 18), (6, 7), (6, 18), (7, 8), (7, 17), (7, 18), (8, 9), (8, 17), (9, 10), (9, 15), (9, 17), (10, 11), (10, 15), (11, 15), (11, 21), (12, 13), (12, 14), (12, 16), (12, 19), (12, 20), (13, 14), (13, 16), (14, 20), (15, 16), (15, 17), (15, 19), (15, 21), (16, 17), (16, 18), (16, 19), (17, 18), (19, 20), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [13, 14, 38], [[13, 14, 38]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 38]]⟩,
  ⟨[(1, 3)], 1, [9, 10], [[9, 10, 14]]⟩,
  ⟨[(1, 3)], 2, [11, 37], [[34, 37, 40], [10, 11, 40]]⟩,
  ⟨[], 1, [36, 49], [[36, 37, 49]]⟩,
  ⟨[(4, 5)], 1, [35, 47], [[35, 36, 47]]⟩,
  ⟨[], 1, [41, 43], [[41, 43, 47]]⟩,
  ⟨[(4, 7)], 1, [4, 5], [[4, 5, 49]]⟩,
  ⟨[(4, 8)], 2, [6, 44], [[4, 6, 50], [43, 44, 50]]⟩,
  ⟨[(2, 7), (5, 8)], 2, [39], [[33, 35, 39]]⟩,
  ⟨[(0, 6)], 2, [12, 17], [[12, 13, 16], [16, 17, 39]]⟩,
  ⟨[(0, 7)], 1, [42, 45], [[41, 42, 45]]⟩,
  ⟨[(0, 7)], 2, [18, 48], [[45, 46, 48], [17, 18, 46]]⟩,
  ⟨[(3, 7), (4, 8)], 2, [3, 7], [[7, 8, 11], [3, 5, 8]]⟩,
  ⟨[(5, 8)], 1, [31, 32], [[31, 32, 44]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(2, 8)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(4, 8)], 1, [22, 23], [[22, 23, 48]]⟩,
  ⟨[(3, 8)], 2, [15, 19], [[19, 20, 23], [15, 18, 20]]⟩,
  ⟨[(0, 9)], 1, [27, 28], [[27, 28, 42]]⟩,
  ⟨[(3, 9)], 2, [21, 24], [[24, 25, 28], [21, 22, 25]]⟩,
  ⟨[(2, 9), (3, 10)], 2, [26, 29], [[29, 30, 31], [26, 27, 30]]⟩,
  ⟨[(0, 4), (1, 7), (2, 5), (3, 7), (4, 6), (5, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[8589943433, 8841, 1161, 153653897, 135817, 4756105, 266889, 17, 33, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [8], [], [12], [], [], [11, 12], [], [], [27], [], [16], [], [], [], [6], [], [], [5, 6], [], [3], [], [], [2, 3], [], [1], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [27, 28, 29], [16, 17, 18], [11, 12, 21, 24, 25, 26, 27, 28, 29], [11, 12, 25, 26, 27, 28, 29], [27, 29], [16, 17], [11, 12, 26], [2, 3, 4, 5, 6, 7, 13, 14, 15], [2, 3, 4], [2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [5, 6, 7, 13, 14], [14], [11, 12, 16, 17, 18, 21, 23, 24, 25, 26, 27, 28, 29], [5, 6, 7], [21], [8, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0525


open D0525
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0525
namespace Bench.D0526
namespace D0526
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 20), (1, 21), (2, 3), (2, 20), (3, 4), (3, 14), (3, 20), (4, 5), (4, 13), (4, 14), (5, 6), (5, 13), (5, 18), (6, 7), (6, 15), (6, 18), (7, 8), (7, 15), (7, 16), (8, 9), (8, 16), (9, 10), (9, 12), (9, 16), (10, 11), (10, 12), (10, 19), (11, 19), (11, 21), (12, 13), (12, 16), (12, 17), (12, 19), (13, 14), (13, 17), (13, 18), (13, 19), (14, 19), (14, 20), (15, 16), (15, 17), (15, 18), (16, 17), (17, 18), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [44, 45, 47], [[44, 45, 47]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 47]]⟩,
  ⟨[(0, 3)], 1, [43, 46], [[43, 44, 46]]⟩,
  ⟨[(2, 3)], 2, [33, 34], [[33, 35, 38], [34, 35, 46]]⟩,
  ⟨[(2, 4)], 1, [21, 22], [[21, 22, 43]]⟩,
  ⟨[], 1, [20, 24], [[20, 22, 24]]⟩,
  ⟨[(2, 5)], 2, [23, 26], [[23, 24, 27], [26, 27, 34]]⟩,
  ⟨[(1, 5), (4, 6)], 2, [17, 19], [[18, 19, 45], [17, 18, 21]]⟩,
  ⟨[(3, 6)], 1, [36, 40], [[33, 36, 40]]⟩,
  ⟨[(4, 7)], 2, [25, 30], [[29, 30, 36], [25, 26, 29]]⟩,
  ⟨[(0, 6), (3, 7)], 2, [14, 15], [[14, 16, 19], [15, 16, 39]]⟩,
  ⟨[], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(4, 7)], 2, [13, 41], [[12, 13, 37], [37, 40, 41]]⟩,
  ⟨[(7, 8)], 1, [8, 9], [[8, 9, 13]]⟩,
  ⟨[(7, 8)], 2, [10, 48], [[9, 10, 42], [41, 42, 48]]⟩,
  ⟨[], 1, [49, 50], [[48, 49, 50]]⟩,
  ⟨[(9, 10)], 1, [31, 32], [[31, 32, 49]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(9, 10)], 2, [0, 4], [[4, 5, 50], [0, 2, 5]]⟩,
  ⟨[(3, 10), (9, 11)], 2, [28], [[28, 30, 31]]⟩,
  ⟨[(8, 10)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(0, 3), (1, 9), (2, 10), (3, 7), (5, 6), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[76695881, 4425, 585, 280905, 4344137, 34436434249, 67913, 1116883273, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [4], [], [1], [], [], [0, 1], [], [], [10], [], [13], [], [], [], [14], [], [20], [], [], [23], [], [], [21, 23], [], [17], [], [2], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [21, 22, 23], [], [16, 17], [10, 11], [13, 14, 15, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29], [13, 15], [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 8], [20, 24], [20, 21, 22, 23, 24, 26, 27], [14, 19], [21, 22, 23, 26], [14, 19, 20, 21, 22, 23, 24, 26, 27, 29], [0, 1, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0526


open D0526
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0526
namespace Bench.D0527
namespace D0527
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 20), (1, 21), (2, 3), (2, 20), (3, 4), (3, 18), (3, 20), (4, 5), (4, 17), (4, 18), (5, 6), (5, 12), (5, 17), (6, 7), (6, 12), (7, 8), (7, 12), (7, 13), (8, 9), (8, 13), (8, 14), (9, 10), (9, 14), (9, 15), (10, 11), (10, 15), (10, 19), (11, 19), (11, 21), (12, 13), (12, 16), (12, 17), (13, 14), (13, 16), (14, 15), (14, 16), (15, 16), (15, 17), (15, 19), (16, 17), (17, 18), (17, 19), (18, 19), (18, 20), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [40, 41, 43], [[40, 41, 43]]⟩,
  ⟨[(0, 2)], 1, [38, 39], [[38, 39, 40]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 39]]⟩,
  ⟨[(0, 3)], 2, [33, 35], [[34, 35, 43], [33, 34, 37]]⟩,
  ⟨[(2, 4)], 1, [26, 27], [[26, 27, 38]]⟩,
  ⟨[(0, 5)], 2, [22, 23], [[22, 24, 26], [23, 24, 36]]⟩,
  ⟨[(0, 5)], 1, [25, 29], [[25, 27, 29]]⟩,
  ⟨[(1, 5)], 2, [30, 45], [[29, 30, 42], [41, 42, 45]]⟩,
  ⟨[(0, 5), (3, 6)], 2, [19, 20], [[19, 21, 23], [20, 21, 33]]⟩,
  ⟨[(3, 6)], 1, [44, 46], [[44, 45, 46]]⟩,
  ⟨[(6, 7)], 1, [12, 13], [[12, 13, 44]]⟩,
  ⟨[], 1, [8, 9], [[8, 9, 13]]⟩,
  ⟨[(6, 8)], 2, [10, 48], [[9, 10, 47], [46, 47, 48]]⟩,
  ⟨[(0, 9)], 1, [28, 31], [[28, 30, 31]]⟩,
  ⟨[(0, 9)], 2, [32, 50], [[31, 32, 49], [48, 49, 50]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [11, 15], [[15, 16, 35], [11, 12, 16]]⟩,
  ⟨[(2, 10)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(7, 9)], 2, [0, 4], [[4, 5, 50], [0, 2, 5]]⟩,
  ⟨[(2, 9), (3, 10)], 2, [14, 17], [[14, 15, 18], [17, 18, 20]]⟩,
  ⟨[(3, 9), (8, 10)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(0, 2), (1, 9), (2, 10), (3, 6), (4, 7), (5, 6), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[35145, 2246985, 17451337, 139086153, 17179904329, 4425, 585, 1112164681, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [5], [], [0], [], [], [0, 1], [], [], [14], [], [], [8], [], [2], [], [2, 3], [], [], [17], [], [], [22], [], [], [21], [], [11], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3, 18], [], [7, 8], [17, 23], [2, 3, 18, 26], [22, 24], [2, 3, 17, 18, 23, 26, 27], [2, 3, 17, 18, 22, 23, 24, 26, 27, 28], [2, 3, 7, 8, 17, 18, 22, 23, 24, 25, 26, 27, 28, 29], [19, 21], [7, 8, 25], [14, 15], [2, 3, 7, 8, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3, 7, 8, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 12], [0, 1, 2, 3, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [4, 5]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0527


open D0527
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0527
namespace Bench.D0528
namespace D0528
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 14), (1, 2), (1, 14), (1, 19), (2, 3), (2, 13), (2, 19), (2, 21), (3, 4), (3, 13), (3, 17), (4, 5), (4, 17), (5, 6), (5, 17), (5, 18), (6, 7), (6, 18), (7, 8), (7, 16), (7, 18), (8, 9), (8, 16), (8, 20), (9, 10), (9, 15), (9, 20), (10, 11), (10, 15), (11, 14), (11, 15), (12, 14), (12, 15), (12, 19), (12, 20), (12, 21), (13, 16), (13, 17), (13, 18), (13, 20), (13, 21), (14, 15), (14, 19), (15, 20), (16, 18), (16, 20), (17, 18), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(0, 2)], 1, [32, 43], [[31, 32, 43]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 43]]⟩,
  ⟨[(0, 4)], 2, [5, 35], [[4, 5, 44], [33, 35, 44]]⟩,
  ⟨[(0, 4)], 1, [36, 45], [[34, 36, 45]]⟩,
  ⟨[(0, 5)], 2, [49, 50], [[36, 37, 50], [35, 37, 49]]⟩,
  ⟨[(0, 5)], 1, [27, 28], [[27, 28, 45]]⟩,
  ⟨[], 1, [23, 25], [[23, 25, 28]]⟩,
  ⟨[], 1, [24, 47], [[24, 25, 47]]⟩,
  ⟨[(0, 7)], 2, [38, 42], [[38, 41, 47], [41, 42, 50]]⟩,
  ⟨[(0, 8)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[(7, 8)], 2, [22, 40], [[21, 22, 46], [38, 40, 46]]⟩,
  ⟨[(3, 8), (4, 9)], 2, [3, 9], [[3, 5, 8], [8, 9, 49]]⟩,
  ⟨[(2, 8), (5, 9)], 2, [26, 29], [[29, 30, 32], [26, 27, 30]]⟩,
  ⟨[(0, 8), (5, 9)], 2, [7], [[7, 9, 42]]⟩,
  ⟨[(4, 8)], 1, [39, 48], [[39, 40, 48]]⟩,
  ⟨[(4, 9)], 2, [6, 12], [[11, 12, 39], [6, 7, 11]]⟩,
  ⟨[(3, 9)], 1, [18, 19], [[18, 19, 22]]⟩,
  ⟨[(4, 9)], 2, [15, 16], [[16, 17, 48], [15, 17, 19]]⟩,
  ⟨[(3, 9)], 2, [10, 13], [[13, 14, 16], [10, 12, 14]]⟩,
  ⟨[(0, 1), (1, 2), (2, 8), (3, 9), (4, 10), (5, 9), (6, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[8589934596, 137, 4, 143959113, 2401353, 4169, 140361, 33, 34907209, 521],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [28], [], [], [], [11], [], [], [6], [], [], [1], [], [0, 1], [], [], [3], [], [], [3, 4], [], [15], [], [], [], [19], [], [10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [9, 10], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28], [24, 25, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 24, 25, 28], [11, 12, 22, 24, 25, 28], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14], [5, 6], [0, 1, 2, 5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15, 16, 18], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28], [24, 28], [19, 20], [3, 4, 13], [15, 18], [0, 1, 2], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 16, 17, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0528


open D0528
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0528
namespace Bench.D0613
namespace D0613
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 15), (1, 2), (1, 13), (1, 15), (2, 3), (2, 13), (2, 18), (3, 4), (3, 18), (4, 5), (4, 17), (4, 18), (5, 6), (5, 17), (6, 7), (6, 12), (6, 17), (7, 8), (7, 12), (7, 14), (7, 20), (8, 9), (8, 20), (9, 10), (9, 19), (9, 20), (10, 11), (10, 19), (11, 15), (11, 19), (12, 13), (12, 14), (12, 17), (12, 21), (13, 15), (13, 17), (13, 18), (13, 21), (14, 16), (14, 20), (14, 21), (15, 16), (15, 19), (15, 21), (16, 19), (16, 20), (16, 21), (17, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [43, 45, 48], [[43, 45, 48]]⟩,
  ⟨[(1, 2)], 1, [36, 39], [[36, 39, 45]]⟩,
  ⟨[(1, 3)], 1, [40, 42], [[40, 42, 48]]⟩,
  ⟨[(1, 3)], 2, [32, 33], [[32, 35, 39], [33, 35, 42]]⟩,
  ⟨[(0, 4)], 1, [44, 46], [[43, 44, 46]]⟩,
  ⟨[(1, 4)], 2, [41, 50], [[40, 41, 47], [46, 47, 50]]⟩,
  ⟨[(1, 5)], 1, [30, 31], [[30, 31, 44]]⟩,
  ⟨[(5, 6)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(2, 5)], 2, [0, 4], [[4, 5, 36], [0, 2, 5]]⟩,
  ⟨[(0, 5), (4, 6)], 2, [20, 22], [[21, 22, 41], [20, 21, 33]]⟩,
  ⟨[(5, 6)], 1, [16, 17], [[16, 17, 20]]⟩,
  ⟨[(3, 6)], 2, [18, 37], [[32, 34, 37], [17, 18, 34]]⟩,
  ⟨[(5, 7)], 1, [19, 24], [[19, 22, 24]]⟩,
  ⟨[(1, 7)], 2, [23, 26], [[23, 24, 27], [26, 27, 50]]⟩,
  ⟨[(2, 7)], 2, [25, 28], [[25, 26, 29], [28, 29, 31]]⟩,
  ⟨[(4, 8)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(5, 8)], 2, [8, 49], [[37, 38, 49], [7, 8, 38]]⟩,
  ⟨[(8, 9)], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[(8, 9)], 2, [9, 12], [[9, 10, 13], [12, 13, 49]]⟩,
  ⟨[(6, 9)], 2, [11, 14], [[11, 12, 15], [14, 15, 18]]⟩,
  ⟨[(1, 5), (2, 8), (3, 6), (4, 9), (5, 10), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[150089, 17, 2181705, 4, 1099513809481, 4681, 265, 76106313, 4278857, 34359888457],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [19], [], [7], [], [], [4], [], [], [2, 4], [], [0], [], [], [0, 1], [], [15], [], [], [], [12], [], [], [10, 12], [], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14], [15, 17], [0, 1, 14], [], [18, 19], [2, 3, 4, 5, 6, 7], [6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 25], [], [16], [15, 17, 26], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15, 17, 18, 19, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 18, 19, 25, 28], [10, 11, 12, 16, 22, 23], [16, 22], [15, 17, 26, 27], [2, 3, 4], [10, 11, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0613


open D0613
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0613
noncomputable def D0443seed1_0 := weave 18 Bench.D0443.init Bench.D0523.init
noncomputable def D0443seed1_1 := weave 18 Bench.D0524.init Bench.D0525.init
noncomputable def D0443seed1_2 := weave 18 Bench.D0526.init Bench.D0527.init
noncomputable def D0443seed1_3 := weave 18 Bench.D0528.init Bench.D0613.init
noncomputable def D0443seed2_0 := weave 19 D0443seed1_0 D0443seed1_1
noncomputable def D0443seed2_1 := weave 19 D0443seed1_2 D0443seed1_3
noncomputable def D0443seed3_0 := weave 20 D0443seed2_0 D0443seed2_1
theorem D0443v0 : Verified Wide12x3.dims Wide12x3.wires D0443seed3_0 0 D0443seed3_0 := start _ _ _
theorem D0443ck6 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 6 D0443seed3_0 = true := by decide +kernel
theorem D0443v6 : Verified Wide12x3.dims Wide12x3.wires D0443seed3_0 6 (validMask Wide12x3.dims) := chunk_verified (n:=6) Wide12x3.good Wide12x3.perm D0443v0 D0443ck6
theorem D0443split3_0 : Full Wide12x2.dims Wide12x2.wires D0443seed2_0 6 ∧ Full Wide12x2.dims Wide12x2.wires D0443seed2_1 6 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0443v6
theorem D0443split2_0 : Full Wide12x1.dims Wide12x1.wires D0443seed1_0 6 ∧ Full Wide12x1.dims Wide12x1.wires D0443seed1_1 6 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0443split3_0.1
theorem D0443split2_1 : Full Wide12x1.dims Wide12x1.wires D0443seed1_2 6 ∧ Full Wide12x1.dims Wide12x1.wires D0443seed1_3 6 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0443split3_0.2
theorem D0443split1_0 : Full gs net Bench.D0443.init 6 ∧ Full gs net Bench.D0523.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0443split2_0.1
theorem D0443split1_1 : Full gs net Bench.D0524.init 6 ∧ Full gs net Bench.D0525.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0443split2_0.2
theorem D0443split1_2 : Full gs net Bench.D0526.init 6 ∧ Full gs net Bench.D0527.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0443split2_1.1
theorem D0443split1_3 : Full gs net Bench.D0528.init 6 ∧ Full gs net Bench.D0613.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0443split2_1.2
theorem Bench.D0443.result : Certified Bench.D0443.D0443.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0443.program_ok routing D0443split1_0.1
#print axioms Bench.D0443.result
theorem Bench.D0523.result : Certified Bench.D0523.D0523.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0523.program_ok routing D0443split1_0.2
#print axioms Bench.D0523.result
theorem Bench.D0524.result : Certified Bench.D0524.D0524.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0524.program_ok routing D0443split1_1.1
#print axioms Bench.D0524.result
theorem Bench.D0525.result : Certified Bench.D0525.D0525.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0525.program_ok routing D0443split1_1.2
#print axioms Bench.D0525.result
theorem Bench.D0526.result : Certified Bench.D0526.D0526.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0526.program_ok routing D0443split1_2.1
#print axioms Bench.D0526.result
theorem Bench.D0527.result : Certified Bench.D0527.D0527.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0527.program_ok routing D0443split1_2.2
#print axioms Bench.D0527.result
theorem Bench.D0528.result : Certified Bench.D0528.D0528.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0528.program_ok routing D0443split1_3.1
#print axioms Bench.D0528.result
theorem Bench.D0613.result : Certified Bench.D0613.D0613.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0613.program_ok routing D0443split1_3.2
#print axioms Bench.D0613.result
