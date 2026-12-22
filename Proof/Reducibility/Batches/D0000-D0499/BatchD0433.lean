import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0433
namespace D0433
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 15), (1, 20), (2, 3), (2, 14), (2, 15), (3, 4), (3, 14), (3, 17), (4, 5), (4, 17), (4, 18), (5, 6), (5, 18), (6, 7), (6, 16), (6, 18), (7, 8), (7, 12), (7, 16), (8, 9), (8, 12), (9, 10), (9, 12), (9, 13), (10, 11), (10, 13), (11, 13), (11, 20), (12, 13), (12, 16), (12, 17), (12, 19), (13, 19), (13, 20), (14, 15), (14, 17), (14, 19), (15, 19), (15, 20), (16, 17), (16, 18), (17, 18), (17, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 37], [[30, 31, 37]]⟩,
  ⟨[(0, 2)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 42], [[4, 5, 42]]⟩,
  ⟨[(0, 3)], 2, [36, 41], [[41, 42, 47], [36, 37, 47]]⟩,
  ⟨[], 1, [38, 40], [[38, 40, 41]]⟩,
  ⟨[(0, 5)], 2, [3, 7], [[3, 4, 8], [7, 8, 38]]⟩,
  ⟨[], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(0, 5)], 2, [11, 46], [[10, 11, 39], [39, 40, 46]]⟩,
  ⟨[(3, 5)], 2, [32, 34], [[32, 35, 36], [34, 35, 46]]⟩,
  ⟨[(1, 6)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[(5, 6)], 2, [25, 26], [[25, 27, 29], [26, 27, 32]]⟩,
  ⟨[(1, 7)], 1, [33, 43], [[33, 34, 43]]⟩,
  ⟨[(7, 8)], 1, [21, 22], [[21, 22, 33]]⟩,
  ⟨[(1, 9)], 2, [20, 23], [[20, 21, 24], [23, 24, 26]]⟩,
  ⟨[(7, 9)], 1, [44, 45], [[43, 44, 45]]⟩,
  ⟨[(3, 9)], 2, [9, 14], [[13, 14, 45], [9, 11, 13]]⟩,
  ⟨[(1, 9), (3, 10)], 2, [17, 19], [[18, 19, 44], [17, 18, 22]]⟩,
  ⟨[(3, 9)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(0, 2), (1, 4), (3, 4), (4, 9), (5, 10), (6, 9), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2265673, 143823433, 137, 17, 299593, 2121, 16969, 34362004041, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [25], [], [], [19], [], [18], [], [], [5], [], [], [0], [], [], [0, 1], [], [], [3], [], [7], [], [7, 8], [], [], [11], [11, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [7, 8, 12], [3, 9], [0, 1, 2, 3, 4, 5, 6, 9, 10], [], [7, 8, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [19, 20], [16, 18], [0, 1, 2, 3, 4, 5, 6, 9, 10, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 9, 10, 15, 16, 17, 18, 19, 20, 21], [24, 25], [0, 1, 2, 4, 5, 6], [0, 1, 2], [4, 5], [0, 1, 2, 3, 4, 5, 6, 9, 10, 15], [0, 1, 2, 3, 4, 5, 6, 9, 10, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0433


open D0433
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0433
namespace Bench.D0434
namespace D0434
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 18), (3, 4), (3, 13), (3, 18), (4, 5), (4, 13), (4, 14), (5, 6), (5, 14), (6, 7), (6, 14), (6, 19), (7, 8), (7, 19), (8, 9), (8, 16), (8, 19), (9, 10), (9, 16), (9, 17), (10, 11), (10, 15), (10, 17), (11, 15), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 15), (13, 18), (13, 20), (14, 16), (14, 19), (15, 17), (15, 20), (16, 17), (16, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 44], [[30, 31, 44]]⟩,
  ⟨[], 1, [38, 40], [[38, 40, 44]]⟩,
  ⟨[], 1, [39, 47], [[39, 40, 47]]⟩,
  ⟨[(0, 3)], 2, [0, 4], [[4, 5, 47], [0, 2, 5]]⟩,
  ⟨[(1, 4)], 1, [27, 28], [[27, 28, 30]]⟩,
  ⟨[(2, 5)], 1, [32, 34], [[32, 34, 38]]⟩,
  ⟨[(2, 5)], 2, [29, 36], [[28, 29, 43], [34, 36, 43]]⟩,
  ⟨[(1, 6)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(0, 6)], 2, [6, 9], [[6, 7, 10], [9, 10, 39]]⟩,
  ⟨[(1, 7)], 1, [35, 45], [[35, 36, 45]]⟩,
  ⟨[(2, 8)], 2, [37, 41], [[33, 35, 41], [32, 33, 37]]⟩,
  ⟨[(2, 7), (5, 8)], 2, [24, 25], [[25, 26, 45], [24, 26, 29]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 25]]⟩,
  ⟨[(5, 8)], 2, [23, 42], [[41, 42, 46], [22, 23, 46]]⟩,
  ⟨[(1, 8), (2, 9)], 2, [8, 13], [[12, 13, 37], [8, 9, 12]]⟩,
  ⟨[], 1, [11, 15], [[11, 13, 15]]⟩,
  ⟨[(2, 9)], 2, [14, 18], [[14, 15, 17], [17, 18, 42]]⟩,
  ⟨[(1, 9)], 2, [16, 19], [[19, 20, 23], [16, 18, 20]]⟩,
  ⟨[(0, 3), (1, 3), (2, 6), (3, 8), (4, 6), (5, 8), (6, 9), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4294967881, 585, 8521, 287918409, 4802889, 69814601, 17, 280905, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [23], [], [17], [], [], [15, 17], [], [6], [], [], [4], [], [2, 4], [], [], [1], [], [], [0, 1], [], [9], [], [], [], [11], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [5, 6, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20], [15, 16, 17], [15, 16, 17, 22, 23, 24], [0, 1, 2, 3, 4, 7, 8], [2, 3, 4], [11, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25], [9, 10], [0, 1, 8], [22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0434


open D0434
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0434
namespace Bench.D0435
namespace D0435
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 13), (1, 20), (2, 3), (2, 13), (2, 16), (3, 4), (3, 14), (3, 16), (3, 18), (4, 5), (4, 18), (5, 6), (5, 18), (5, 19), (6, 7), (6, 19), (7, 8), (7, 12), (7, 19), (8, 9), (8, 12), (9, 10), (9, 12), (9, 17), (10, 11), (10, 17), (11, 17), (11, 20), (12, 14), (12, 15), (12, 17), (12, 19), (13, 15), (13, 16), (13, 17), (13, 20), (14, 15), (14, 16), (14, 18), (14, 19), (15, 16), (15, 17), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [10, 11, 41], [[10, 11, 41]]⟩,
  ⟨[(1, 2)], 1, [6, 8], [[6, 8, 11]]⟩,
  ⟨[], 1, [7, 37], [[7, 8, 37]]⟩,
  ⟨[(1, 3)], 2, [36, 40], [[36, 37, 44], [40, 41, 44]]⟩,
  ⟨[(3, 4)], 1, [38, 45], [[36, 38, 45]]⟩,
  ⟨[(3, 4)], 2, [32, 34], [[33, 34, 45], [32, 33, 40]]⟩,
  ⟨[(4, 5)], 1, [35, 43], [[32, 35, 43]]⟩,
  ⟨[(0, 5)], 2, [12, 47], [[42, 43, 47], [10, 12, 42]]⟩,
  ⟨[(3, 6)], 1, [39, 46], [[38, 39, 46]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 46]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(6, 7)], 2, [0, 4], [[0, 2, 5], [4, 5, 39]]⟩,
  ⟨[(1, 7)], 2, [3], [[3, 4, 7]]⟩,
  ⟨[(5, 7)], 1, [9, 14], [[9, 12, 14]]⟩,
  ⟨[(3, 7)], 2, [13, 17], [[13, 14, 16], [16, 17, 47]]⟩,
  ⟨[(0, 8)], 1, [21, 22], [[21, 22, 35]]⟩,
  ⟨[(0, 8)], 2, [15, 18], [[18, 19, 22], [15, 17, 19]]⟩,
  ⟨[(6, 9)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[(4, 9)], 2, [25, 26], [[25, 27, 29], [26, 27, 34]]⟩,
  ⟨[(0, 9)], 2, [20, 23], [[23, 24, 26], [20, 21, 24]]⟩,
  ⟨[(0, 1), (1, 5), (4, 7), (5, 8), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2400841, 17, 1097, 8592335433, 265, 143958601, 4169, 139849, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [12], [], [11], [], [], [], [26], [], [], [10], [], [8, 10], [], [], [6], [], [], [5, 6], [], [1], [], [0, 1], [], [], [2], [2, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6, 7, 8, 9, 10, 17, 18, 19], [], [0, 1, 3], [5, 6, 7], [5, 6, 7, 8, 9, 10, 11, 17, 18, 19, 21, 23, 24, 25, 26, 27], [11, 25], [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [12, 13], [5, 6, 7, 8, 9, 10, 17, 18, 19, 21], [26, 27], [18], [8, 9, 10, 17, 18], [5, 6, 7, 8, 9, 10, 17, 18, 19, 21, 24, 26, 27], [0, 1, 3, 20], [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [8, 9, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0435


open D0435
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0435
namespace Bench.D0436
namespace D0436
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 15), (1, 2), (1, 15), (1, 17), (2, 3), (2, 17), (2, 20), (3, 4), (3, 20), (4, 5), (4, 14), (4, 20), (5, 6), (5, 13), (5, 14), (6, 7), (6, 13), (6, 19), (7, 8), (7, 12), (7, 19), (8, 9), (8, 12), (9, 10), (9, 12), (9, 16), (10, 11), (10, 16), (11, 15), (11, 16), (12, 16), (12, 18), (12, 19), (13, 14), (13, 18), (13, 19), (14, 17), (14, 18), (14, 20), (15, 16), (15, 17), (16, 17), (16, 18), (17, 18), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 37, 47], [[36, 37, 47]]⟩,
  ⟨[(1, 2)], 1, [18, 19], [[18, 19, 37]]⟩,
  ⟨[(2, 3)], 1, [14, 15], [[14, 15, 18]]⟩,
  ⟨[(0, 3)], 2, [16, 39], [[15, 16, 35], [35, 36, 39]]⟩,
  ⟨[(1, 4)], 1, [33, 34], [[33, 34, 47]]⟩,
  ⟨[(2, 4)], 2, [17, 21], [[17, 19, 22], [21, 22, 34]]⟩,
  ⟨[(1, 5)], 1, [38, 45], [[38, 39, 45]]⟩,
  ⟨[(2, 5)], 2, [32, 43], [[43, 44, 45], [32, 33, 44]]⟩,
  ⟨[(1, 6)], 1, [20, 24], [[20, 21, 24]]⟩,
  ⟨[(5, 6)], 2, [23, 27], [[23, 24, 26], [26, 27, 32]]⟩,
  ⟨[(1, 7)], 1, [41, 42], [[41, 42, 43]]⟩,
  ⟨[(7, 8)], 1, [30, 31], [[30, 31, 41]]⟩,
  ⟨[(8, 9)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(7, 8)], 2, [0, 5], [[4, 5, 42], [0, 2, 4]]⟩,
  ⟨[(1, 8), (7, 9)], 2, [25, 28], [[28, 29, 31], [25, 27, 29]]⟩,
  ⟨[(2, 9)], 1, [40, 46], [[38, 40, 46]]⟩,
  ⟨[(3, 10)], 2, [11, 13], [[11, 12, 16], [12, 13, 40]]⟩,
  ⟨[(3, 9), (7, 10)], 2, [3, 8], [[7, 8, 46], [3, 5, 7]]⟩,
  ⟨[(7, 9)], 2, [6, 9], [[6, 8, 10], [9, 10, 13]]⟩,
  ⟨[(0, 1), (1, 7), (2, 9), (3, 10), (4, 10), (5, 7), (6, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2247241, 35401, 4681, 4, 143805001, 33, 8592181833, 543305, 265],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [10], [], [], [3], [], [], [0], [], [], [0, 1], [], [], [4], [], [25], [], [], [], [20], [], [16], [], [14, 16], [], [], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [7, 8], [14, 15, 16], [], [20, 21], [4, 23], [20, 21, 22, 25, 26, 27], [25, 26], [0, 1, 2, 3, 5, 6], [4, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 5], [0, 1, 2, 3, 4, 5, 6, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [9, 10], [0, 1, 2, 3, 4, 5, 6, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [14, 15, 16, 18], [0, 1, 2, 3, 4, 5, 6, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3], [20, 21, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0436


open D0436
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0436
namespace Bench.D0440
namespace D0440
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 17), (2, 19), (3, 4), (3, 17), (4, 5), (4, 17), (4, 18), (5, 6), (5, 16), (5, 18), (6, 7), (6, 16), (7, 8), (7, 13), (7, 16), (8, 9), (8, 12), (8, 13), (9, 10), (9, 12), (9, 14), (10, 11), (10, 14), (11, 14), (11, 20), (12, 13), (12, 14), (12, 15), (13, 15), (13, 16), (14, 15), (14, 19), (14, 20), (15, 16), (15, 18), (15, 19), (16, 18), (17, 18), (17, 19), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [20, 21, 36], [[20, 21, 36]]⟩,
  ⟨[(0, 2)], 1, [19, 24], [[19, 20, 24]]⟩,
  ⟨[], 1, [23, 32], [[23, 24, 32]]⟩,
  ⟨[(0, 3)], 2, [34, 40], [[32, 34, 35], [35, 36, 40]]⟩,
  ⟨[], 1, [41, 43], [[40, 41, 43]]⟩,
  ⟨[(4, 5)], 1, [42, 46], [[41, 42, 46]]⟩,
  ⟨[], 1, [44, 45], [[44, 45, 46]]⟩,
  ⟨[(4, 7)], 1, [15, 16], [[15, 16, 43]]⟩,
  ⟨[(6, 7)], 2, [11, 12], [[11, 13, 16], [12, 13, 44]]⟩,
  ⟨[(1, 7), (6, 8)], 2, [14, 17], [[17, 18, 21], [14, 15, 18]]⟩,
  ⟨[(3, 7), (5, 8)], 2, [33, 38], [[33, 34, 37], [37, 38, 42]]⟩,
  ⟨[(0, 8)], 2, [22, 27], [[22, 23, 26], [26, 27, 33]]⟩,
  ⟨[(6, 8)], 1, [9, 10], [[9, 10, 12]]⟩,
  ⟨[(4, 8)], 2, [6, 8], [[6, 7, 10], [7, 8, 45]]⟩,
  ⟨[(0, 9)], 1, [39, 47], [[38, 39, 47]]⟩,
  ⟨[(0, 9)], 2, [3, 5], [[4, 5, 47], [3, 4, 8]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(0, 10)], 2, [30], [[30, 31, 39]]⟩,
  ⟨[(6, 9)], 2, [25, 28], [[25, 27, 29], [28, 29, 30]]⟩,
  ⟨[(1, 6), (2, 8), (3, 4), (4, 6), (5, 6), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9062985, 1198665, 139086409, 17188932169, 35401, 137, 8777, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [4], [], [], [6], [], [8], [], [8, 10], [], [], [], [17], [], [16], [], [], [15, 16], [], [], [26], [], [11], [], [], [0], [0, 1], [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [25, 26], [11, 12], [], [23, 25, 26], [15, 16, 27], [11, 12, 13], [6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [15, 16, 23, 24, 25, 26, 27], [15, 16, 17, 19, 22, 23, 24, 25, 26, 27], [6, 8, 9, 10, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [17, 19], [8, 10, 18], [6, 9], [6, 8, 9, 10, 18, 20], [4, 5]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0440


open D0440
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0440
namespace Bench.D0446
namespace D0446
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 16), (1, 17), (1, 20), (2, 3), (2, 15), (2, 17), (3, 4), (3, 15), (4, 5), (4, 15), (4, 19), (5, 6), (5, 19), (6, 7), (6, 14), (6, 19), (7, 8), (7, 14), (8, 9), (8, 12), (8, 14), (9, 10), (9, 12), (9, 18), (10, 11), (10, 18), (11, 18), (11, 20), (12, 13), (12, 14), (12, 16), (12, 18), (12, 19), (13, 15), (13, 16), (13, 17), (13, 19), (14, 19), (15, 17), (15, 19), (16, 17), (16, 18), (16, 20), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [37, 39, 42], [[37, 39, 42]]⟩,
  ⟨[(1, 2)], 1, [38, 44], [[38, 39, 44]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 44]]⟩,
  ⟨[(1, 3)], 2, [3, 8], [[3, 5, 9], [8, 9, 42]]⟩,
  ⟨[(0, 4)], 1, [40, 43], [[37, 40, 43]]⟩,
  ⟨[(2, 5)], 2, [34, 36], [[32, 34, 38], [32, 36, 40]]⟩,
  ⟨[(1, 5)], 1, [6, 46], [[4, 6, 46]]⟩,
  ⟨[(4, 5)], 2, [35, 47], [[45, 46, 47], [34, 35, 45]]⟩,
  ⟨[(4, 6)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(4, 6)], 2, [30], [[30, 31, 47]]⟩,
  ⟨[(5, 6)], 1, [26, 27], [[26, 27, 35]]⟩,
  ⟨[(1, 7)], 1, [33, 41], [[33, 36, 41]]⟩,
  ⟨[(6, 8)], 2, [22, 24], [[22, 23, 26], [23, 24, 33]]⟩,
  ⟨[(1, 7), (5, 8)], 2, [25, 28], [[25, 27, 29], [28, 29, 30]]⟩,
  ⟨[(5, 8)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[(6, 8)], 2, [17, 19], [[17, 18, 21], [18, 19, 41]]⟩,
  ⟨[(2, 9)], 1, [13, 14], [[13, 14, 43]]⟩,
  ⟨[(0, 10)], 2, [7, 10], [[10, 11, 13], [7, 8, 11]]⟩,
  ⟨[(0, 9), (2, 10)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(0, 4), (1, 3), (2, 4), (3, 4), (4, 9), (5, 10), (6, 8), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9606281, 4304573577, 300169, 265, 17, 33, 139629705, 17545, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [16], [], [], [23], [], [3], [], [2, 3], [], [], [0], [], [], [0, 1], [], [5], [], [], [5, 7], [], [10], [], [], [8], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [5, 7, 11], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 20, 21, 22, 23, 24, 25, 26, 27], [10, 13], [0, 1, 5, 6, 7, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 21, 22, 23, 24, 27], [0, 1, 5, 6, 7, 11, 12, 21], [0, 1, 6], [23, 24], [2, 3, 4], [25], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 18, 20, 21, 22, 23, 24, 25, 26, 27], [16, 19], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0446


open D0446
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0446
namespace Bench.D0447
namespace D0447
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 17), (1, 20), (2, 3), (2, 16), (2, 20), (3, 4), (3, 16), (4, 5), (4, 14), (4, 16), (5, 6), (5, 14), (6, 7), (6, 12), (6, 14), (7, 8), (7, 12), (7, 18), (8, 9), (8, 18), (9, 10), (9, 13), (9, 15), (9, 18), (10, 11), (10, 15), (11, 15), (11, 17), (12, 14), (12, 18), (12, 19), (13, 15), (13, 16), (13, 17), (13, 18), (13, 19), (13, 20), (14, 16), (14, 19), (15, 17), (16, 19), (16, 20), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 43], [[30, 31, 43]]⟩,
  ⟨[], 1, [35, 37], [[35, 37, 43]]⟩,
  ⟨[(0, 3)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(0, 3)], 2, [5, 40], [[37, 40, 46], [4, 5, 46]]⟩,
  ⟨[(2, 4)], 1, [25, 26], [[25, 26, 35]]⟩,
  ⟨[(1, 4)], 2, [24, 28], [[24, 26, 29], [28, 29, 30]]⟩,
  ⟨[(2, 5)], 1, [36, 45], [[36, 40, 45]]⟩,
  ⟨[(1, 6)], 1, [27, 38], [[25, 27, 38]]⟩,
  ⟨[(5, 6)], 2, [44, 47], [[38, 39, 47], [36, 39, 44]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 47]]⟩,
  ⟨[(6, 7)], 2, [32, 41], [[32, 34, 42], [41, 42, 44]]⟩,
  ⟨[(1, 7), (3, 8)], 2, [3, 7], [[3, 5, 8], [7, 8, 45]]⟩,
  ⟨[(1, 8)], 1, [17, 18], [[17, 18, 32]]⟩,
  ⟨[(6, 9)], 2, [16, 21], [[20, 21, 33], [16, 17, 20]]⟩,
  ⟨[(3, 9)], 1, [12, 13], [[12, 13, 41]]⟩,
  ⟨[(1, 9)], 2, [6, 9], [[6, 7, 10], [9, 10, 13]]⟩,
  ⟨[(1, 9), (6, 10)], 2, [11, 14], [[11, 12, 15], [14, 15, 18]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [19, 22], [[19, 21, 23], [22, 23, 27]]⟩,
  ⟨[(1, 7), (2, 7), (3, 6), (4, 6), (6, 8), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[150089, 38357577, 4681, 71912009, 137, 4, 2181705, 17180019273, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [24], [], [], [], [10], [], [4], [], [], [4, 5], [], [2], [], [], [2, 3], [], [8], [], [], [0], [], [], [], [0, 1], [], [19], [19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [2, 3, 9], [7, 8], [], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24], [0, 1, 17], [0, 1, 7, 8, 14, 15, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [4, 5, 6], [2, 3, 9, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25], [2, 3, 4, 5, 6, 9, 12, 13], [10, 11], [23, 24], [7, 8, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0447


open D0447
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0447
namespace Bench.D0448
namespace D0448
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 18), (3, 4), (3, 14), (3, 18), (4, 5), (4, 14), (4, 16), (4, 19), (5, 6), (5, 19), (6, 7), (6, 13), (6, 19), (7, 8), (7, 13), (8, 9), (8, 12), (8, 13), (9, 10), (9, 12), (9, 17), (10, 11), (10, 17), (11, 17), (11, 20), (12, 13), (12, 16), (12, 17), (13, 16), (13, 19), (14, 15), (14, 16), (14, 18), (15, 16), (15, 17), (15, 18), (15, 20), (16, 17), (16, 19), (17, 20), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [13, 14, 45], [[13, 14, 45]]⟩,
  ⟨[(0, 2)], 1, [12, 38], [[12, 13, 38]]⟩,
  ⟨[], 1, [37, 40], [[37, 38, 40]]⟩,
  ⟨[(0, 4)], 1, [35, 36], [[35, 36, 45]]⟩,
  ⟨[(4, 5)], 1, [32, 33], [[32, 33, 35]]⟩,
  ⟨[(0, 5)], 2, [34, 41], [[33, 34, 44], [40, 41, 44]]⟩,
  ⟨[(3, 6)], 1, [39, 42], [[37, 39, 42]]⟩,
  ⟨[(2, 7)], 2, [8, 10], [[9, 10, 39], [8, 9, 12]]⟩,
  ⟨[(2, 6), (3, 7)], 2, [46, 47], [[41, 43, 46], [42, 43, 47]]⟩,
  ⟨[(1, 7)], 1, [11, 16], [[11, 14, 16]]⟩,
  ⟨[(4, 7)], 2, [15, 18], [[18, 19, 36], [15, 16, 19]]⟩,
  ⟨[(3, 8)], 1, [6, 7], [[6, 7, 10]]⟩,
  ⟨[(1, 8)], 2, [3, 5], [[3, 4, 7], [4, 5, 47]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(6, 9)], 2, [30], [[30, 31, 46]]⟩,
  ⟨[(0, 9)], 1, [23, 24], [[23, 24, 32]]⟩,
  ⟨[(3, 9)], 2, [17, 20], [[17, 18, 21], [20, 21, 24]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [22, 27], [[22, 23, 26], [26, 27, 34]]⟩,
  ⟨[(0, 9)], 2, [25, 28], [[25, 27, 29], [28, 29, 30]]⟩,
  ⟨[(0, 6), (1, 8), (2, 8), (3, 8), (5, 7), (6, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9603401, 297289, 585, 137438954057, 8521, 139626825, 17, 16713, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [9], [], [10], [], [], [10, 12], [], [19], [], [], [], [15], [], [], [14, 15], [], [4], [], [], [4, 5], [], [2], [], [], [0], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [4, 5, 6], [4, 5, 6, 13, 14, 15, 23, 24, 27], [2, 3], [13, 14, 15, 24, 27], [13, 14, 15], [], [19, 26], [10, 12, 18], [19, 25, 26], [2, 3, 4, 5, 6, 13, 14, 15, 19, 21, 22, 23, 24, 25, 26, 27], [10, 12, 18, 20], [9, 10, 11, 12, 17, 18, 20], [2, 3, 4, 5, 6, 13, 14, 15, 21, 23, 24, 27], [27], [2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [9, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0448


open D0448
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0448
noncomputable def D0433seed1_0 := weave 18 Bench.D0433.init Bench.D0434.init
noncomputable def D0433seed1_1 := weave 18 Bench.D0435.init Bench.D0436.init
noncomputable def D0433seed1_2 := weave 18 Bench.D0440.init Bench.D0446.init
noncomputable def D0433seed1_3 := weave 18 Bench.D0447.init Bench.D0448.init
noncomputable def D0433seed2_0 := weave 19 D0433seed1_0 D0433seed1_1
noncomputable def D0433seed2_1 := weave 19 D0433seed1_2 D0433seed1_3
noncomputable def D0433seed3_0 := weave 20 D0433seed2_0 D0433seed2_1
theorem D0433v0 : Verified Wide12x3.dims Wide12x3.wires D0433seed3_0 0 D0433seed3_0 := start _ _ _
theorem D0433ck7 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 7 D0433seed3_0 = true := by decide +kernel
theorem D0433v7 : Verified Wide12x3.dims Wide12x3.wires D0433seed3_0 7 (validMask Wide12x3.dims) := chunk_verified (n:=7) Wide12x3.good Wide12x3.perm D0433v0 D0433ck7
theorem D0433split3_0 : Full Wide12x2.dims Wide12x2.wires D0433seed2_0 7 ∧ Full Wide12x2.dims Wide12x2.wires D0433seed2_1 7 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0433v7
theorem D0433split2_0 : Full Wide12x1.dims Wide12x1.wires D0433seed1_0 7 ∧ Full Wide12x1.dims Wide12x1.wires D0433seed1_1 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0433split3_0.1
theorem D0433split2_1 : Full Wide12x1.dims Wide12x1.wires D0433seed1_2 7 ∧ Full Wide12x1.dims Wide12x1.wires D0433seed1_3 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0433split3_0.2
theorem D0433split1_0 : Full gs net Bench.D0433.init 7 ∧ Full gs net Bench.D0434.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0433split2_0.1
theorem D0433split1_1 : Full gs net Bench.D0435.init 7 ∧ Full gs net Bench.D0436.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0433split2_0.2
theorem D0433split1_2 : Full gs net Bench.D0440.init 7 ∧ Full gs net Bench.D0446.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0433split2_1.1
theorem D0433split1_3 : Full gs net Bench.D0447.init 7 ∧ Full gs net Bench.D0448.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0433split2_1.2
theorem Bench.D0433.result : Certified Bench.D0433.D0433.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0433.program_ok routing D0433split1_0.1
#print axioms Bench.D0433.result
theorem Bench.D0434.result : Certified Bench.D0434.D0434.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0434.program_ok routing D0433split1_0.2
#print axioms Bench.D0434.result
theorem Bench.D0435.result : Certified Bench.D0435.D0435.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0435.program_ok routing D0433split1_1.1
#print axioms Bench.D0435.result
theorem Bench.D0436.result : Certified Bench.D0436.D0436.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0436.program_ok routing D0433split1_1.2
#print axioms Bench.D0436.result
theorem Bench.D0440.result : Certified Bench.D0440.D0440.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0440.program_ok routing D0433split1_2.1
#print axioms Bench.D0440.result
theorem Bench.D0446.result : Certified Bench.D0446.D0446.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0446.program_ok routing D0433split1_2.2
#print axioms Bench.D0446.result
theorem Bench.D0447.result : Certified Bench.D0447.D0447.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0447.program_ok routing D0433split1_3.1
#print axioms Bench.D0447.result
theorem Bench.D0448.result : Certified Bench.D0448.D0448.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0448.program_ok routing D0433split1_3.2
#print axioms Bench.D0448.result
