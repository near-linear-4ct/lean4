import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D1699
namespace D1699
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 14), (2, 15), (2, 19), (3, 4), (3, 13), (3, 15), (4, 5), (4, 13), (5, 6), (5, 13), (5, 18), (6, 7), (6, 18), (7, 8), (7, 12), (7, 18), (8, 9), (8, 12), (9, 10), (9, 12), (9, 17), (10, 11), (10, 17), (11, 17), (11, 20), (12, 14), (12, 16), (12, 17), (12, 18), (12, 19), (13, 15), (13, 16), (13, 18), (14, 15), (14, 16), (14, 19), (15, 16), (16, 18), (17, 19), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [40, 41, 43], [[40, 41, 43]]⟩,
  ⟨[(0, 2)], 1, [7, 8], [[7, 8, 40]]⟩,
  ⟨[(2, 3)], 1, [9, 42], [[7, 9, 42]]⟩,
  ⟨[(1, 3)], 2, [33, 36], [[32, 33, 41], [32, 36, 42]]⟩,
  ⟨[], 1, [34, 45], [[34, 36, 45]]⟩,
  ⟨[], 1, [46, 47], [[45, 46, 47]]⟩,
  ⟨[(1, 5)], 2, [3, 5], [[4, 5, 47], [3, 4, 9]]⟩,
  ⟨[(2, 6)], 1, [6, 12], [[6, 8, 12]]⟩,
  ⟨[(0, 6)], 2, [11, 38], [[11, 12, 37], [37, 38, 43]]⟩,
  ⟨[(3, 6)], 2, [35, 39], [[33, 35, 44], [38, 39, 44]]⟩,
  ⟨[(1, 7)], 1, [30, 31], [[30, 31, 46]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(2, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 7)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[(4, 7)], 2, [25, 26], [[25, 27, 29], [26, 27, 34]]⟩,
  ⟨[(6, 8)], 1, [21, 22], [[21, 22, 35]]⟩,
  ⟨[(6, 9)], 2, [20, 23], [[20, 21, 24], [23, 24, 26]]⟩,
  ⟨[(1, 9)], 1, [16, 17], [[16, 17, 39]]⟩,
  ⟨[(6, 9)], 2, [15, 18], [[15, 17, 19], [18, 19, 22]]⟩,
  ⟨[(3, 9), (6, 10)], 2, [10, 13], [[13, 14, 16], [10, 11, 14]]⟩,
  ⟨[(0, 2), (1, 5), (3, 9), (4, 10), (5, 9), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2401353, 2121, 137, 265, 8592335945, 143959113, 140361, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [11], [], [], [], [20], [], [], [18], [], [1], [], [0, 1], [], [], [2], [], [], [2, 3], [], [5], [], [5, 6], [], [], [8], [8, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 7, 14, 15, 16, 17, 18, 23, 26, 27], [], [5, 6, 9], [2, 3, 7], [0, 1, 2, 3, 4, 7, 14, 15, 16, 17, 18, 20, 23, 24, 25, 26, 27], [16, 18], [0, 1, 2, 3, 4, 7, 14, 15], [0, 1, 4], [26], [0, 1, 2, 3, 4, 7, 14, 15, 16, 17, 18, 26, 27], [20, 25], [0, 1, 2, 3, 4, 7, 14, 15, 16, 17, 18], [2, 3, 7, 14], [0, 1, 2, 3, 4, 5, 6, 7, 9, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [11, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1699


open D1699
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1699
namespace Bench.D1701
namespace D1701
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 12), (1, 20), (2, 3), (2, 12), (2, 19), (3, 4), (3, 15), (3, 19), (4, 5), (4, 14), (4, 15), (5, 6), (5, 14), (5, 18), (6, 7), (6, 18), (7, 8), (7, 17), (7, 18), (8, 9), (8, 17), (9, 10), (9, 13), (9, 17), (10, 11), (10, 13), (11, 13), (11, 20), (12, 13), (12, 17), (12, 19), (12, 20), (13, 17), (13, 20), (14, 15), (14, 16), (14, 18), (15, 16), (15, 19), (16, 17), (16, 18), (16, 19), (17, 18), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [30, 31, 37], [[30, 31, 37]]⟩,
  ⟨[], 1, [32, 35], [[32, 35, 37]]⟩,
  ⟨[(0, 3)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 29]]⟩,
  ⟨[(2, 4)], 2, [27, 33], [[32, 33, 36], [26, 27, 36]]⟩,
  ⟨[(1, 5)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(0, 4)], 2, [0, 4], [[0, 2, 5], [4, 5, 35]]⟩,
  ⟨[], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(1, 5)], 2, [8, 47], [[7, 8, 34], [33, 34, 47]]⟩,
  ⟨[], 1, [43, 45], [[43, 45, 47]]⟩,
  ⟨[], 1, [41, 42], [[41, 42, 45]]⟩,
  ⟨[(7, 8)], 1, [38, 39], [[38, 39, 41]]⟩,
  ⟨[(6, 8)], 2, [40, 46], [[43, 44, 46], [39, 40, 44]]⟩,
  ⟨[(5, 8), (7, 9)], 2, [6, 10], [[10, 11, 42], [6, 8, 11]]⟩,
  ⟨[(6, 8)], 2, [9, 13], [[9, 10, 14], [13, 14, 38]]⟩,
  ⟨[(5, 8)], 2, [12, 17], [[16, 17, 40], [12, 13, 16]]⟩,
  ⟨[(7, 9)], 1, [21, 22], [[21, 22, 46]]⟩,
  ⟨[(7, 9)], 2, [15, 18], [[15, 17, 19], [18, 19, 22]]⟩,
  ⟨[(0, 9), (7, 10)], 2, [20, 23], [[20, 21, 24], [23, 24, 27]]⟩,
  ⟨[(0, 4), (2, 6), (3, 5), (4, 8), (5, 8), (6, 7), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 76845641, 8777, 1097, 549755822665, 2396745, 135753, 265, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [19], [], [18], [], [], [], [10], [], [], [7], [], [6], [], [], [2], [], [], [2, 3], [], [0], [], [], [0, 1], [], [24], [24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [16, 18], [19, 20], [0, 1, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26], [7, 8], [], [5, 6], [7, 8, 13], [9, 10], [2, 3, 4, 5, 6, 11, 12], [5, 6, 12], [7, 8, 9, 10, 13, 14], [2, 3, 4], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1701


open D1701
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1701
namespace Bench.D1702
namespace D1702
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 14), (1, 20), (2, 3), (2, 12), (2, 14), (3, 4), (3, 12), (3, 17), (4, 5), (4, 17), (5, 6), (5, 17), (5, 19), (6, 7), (6, 18), (6, 19), (7, 8), (7, 13), (7, 18), (8, 9), (8, 13), (9, 10), (9, 13), (9, 15), (10, 11), (10, 15), (11, 15), (11, 20), (12, 13), (12, 14), (12, 16), (12, 17), (13, 14), (13, 15), (13, 16), (13, 18), (14, 15), (14, 20), (15, 20), (16, 17), (16, 18), (16, 19), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [15, 16, 46], [[15, 16, 46]]⟩,
  ⟨[], 1, [43, 45], [[43, 45, 46]]⟩,
  ⟨[(1, 3)], 1, [14, 19], [[14, 16, 19]]⟩,
  ⟨[(1, 3)], 2, [18, 44], [[18, 19, 47], [44, 45, 47]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 44]]⟩,
  ⟨[(3, 4)], 2, [17, 21], [[21, 22, 39], [17, 18, 22]]⟩,
  ⟨[(2, 4), (3, 5)], 2, [32, 35], [[34, 35, 43], [32, 34, 38]]⟩,
  ⟨[(4, 5)], 1, [33, 36], [[32, 33, 36]]⟩,
  ⟨[], 1, [37, 40], [[36, 37, 40]]⟩,
  ⟨[], 1, [41, 42], [[40, 41, 42]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 42]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(7, 8)], 2, [0, 4], [[0, 2, 5], [4, 5, 41]]⟩,
  ⟨[(4, 9)], 1, [10, 11], [[10, 11, 35]]⟩,
  ⟨[(5, 10)], 2, [6, 8], [[6, 7, 10], [7, 8, 33]]⟩,
  ⟨[(4, 9)], 2, [3], [[3, 4, 8]]⟩,
  ⟨[(0, 8), (5, 9)], 2, [9, 12], [[9, 11, 13], [12, 13, 15]]⟩,
  ⟨[(6, 9)], 1, [26, 27], [[26, 27, 37]]⟩,
  ⟨[(3, 10)], 2, [20, 23], [[20, 21, 24], [23, 24, 26]]⟩,
  ⟨[(3, 9), (7, 10)], 2, [25, 28], [[25, 27, 29], [28, 29, 30]]⟩,
  ⟨[(1, 5), (2, 4), (3, 8), (4, 6), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 2249289, 17, 143807049, 17179869321, 2121, 283209, 70217, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [11], [], [], [7], [], [8], [], [], [5], [], [5, 6], [], [], [], [25], [], [], [21], [], [2], [], [2, 3], [], [], [0], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6, 8, 10, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [7, 9], [], [8, 10], [5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4], [5, 6, 8, 10, 18, 20, 21, 22, 23, 24, 25, 26, 27], [20, 21], [2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [11, 12], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [8, 10, 18], [5, 6, 8, 10, 18, 23, 24, 25, 26, 27], [5, 6, 8, 10, 18, 26, 27], [5, 6, 27], [23, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1702


open D1702
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1702
namespace Bench.D1707
namespace D1707
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 14), (1, 20), (2, 3), (2, 14), (2, 18), (3, 4), (3, 18), (4, 5), (4, 12), (4, 18), (5, 6), (5, 12), (5, 19), (6, 7), (6, 17), (6, 19), (7, 8), (7, 13), (7, 17), (8, 9), (8, 13), (9, 10), (9, 13), (9, 15), (10, 11), (10, 15), (11, 15), (11, 20), (12, 16), (12, 18), (12, 19), (13, 15), (13, 17), (14, 16), (14, 17), (14, 18), (14, 20), (15, 17), (15, 20), (16, 17), (16, 18), (16, 19), (17, 19), (17, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [32, 34, 45], [[32, 34, 45]]⟩,
  ⟨[], 1, [43, 46], [[43, 45, 46]]⟩,
  ⟨[(2, 3)], 1, [37, 38], [[37, 38, 43]]⟩,
  ⟨[(0, 4)], 2, [33, 39], [[32, 33, 44], [37, 39, 44]]⟩,
  ⟨[(3, 4)], 1, [12, 13], [[12, 13, 33]]⟩,
  ⟨[(1, 5)], 2, [11, 16], [[15, 16, 34], [11, 12, 15]]⟩,
  ⟨[(3, 5)], 1, [7, 8], [[7, 8, 39]]⟩,
  ⟨[(1, 5)], 2, [6, 9], [[6, 8, 10], [9, 10, 13]]⟩,
  ⟨[(1, 6)], 1, [3, 4], [[3, 4, 7]]⟩,
  ⟨[(0, 6)], 2, [5, 47], [[4, 5, 40], [38, 40, 47]]⟩,
  ⟨[(6, 7)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(6, 7)], 2, [30, 41], [[30, 31, 42], [41, 42, 47]]⟩,
  ⟨[(2, 7), (3, 8)], 2, [14, 18], [[18, 19, 46], [14, 16, 19]]⟩,
  ⟨[], 1, [17, 22], [[17, 18, 22]]⟩,
  ⟨[(3, 8)], 2, [21, 35], [[21, 22, 36], [35, 36, 41]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 35]]⟩,
  ⟨[(8, 10)], 2, [20, 23], [[20, 21, 24], [23, 24, 26]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [25, 28], [[25, 27, 29], [28, 29, 30]]⟩,
  ⟨[(0, 6), (1, 6), (2, 5), (3, 6), (5, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 2247241, 17, 143805001, 4294971977, 281161, 265, 68169, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [13], [], [16], [], [], [17], [], [], [17, 18], [], [21], [], [], [], [9], [], [], [7], [], [2], [], [2, 3], [], [], [0], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [17, 18, 22], [20, 21], [2, 3, 4], [5, 7], [16, 17, 18, 19, 22, 23, 24], [8, 9, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [16, 19], [13, 14], [2, 3, 4, 5, 6, 7], [2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [8, 9, 20, 21, 26, 27], [17, 18, 22, 23], [20, 21, 27], [8, 9], [8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1707


open D1707
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1707
namespace Bench.D1781
namespace D1781
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (1, 2), (1, 12), (1, 19), (2, 3), (2, 18), (2, 19), (3, 4), (3, 13), (3, 18), (3, 20), (4, 5), (4, 20), (5, 6), (5, 16), (5, 20), (6, 7), (6, 15), (6, 16), (7, 8), (7, 14), (7, 15), (8, 9), (8, 14), (9, 10), (9, 13), (9, 14), (9, 17), (10, 11), (10, 17), (11, 12), (11, 17), (12, 17), (12, 19), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (13, 20), (14, 15), (15, 16), (16, 20), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[], 1, [33, 34], [[32, 33, 34]]⟩,
  ⟨[], 1, [35, 46], [[34, 35, 46]]⟩,
  ⟨[(0, 3)], 2, [0, 5], [[4, 5, 35], [0, 2, 4]]⟩,
  ⟨[(0, 3)], 1, [45, 47], [[45, 46, 47]]⟩,
  ⟨[(3, 4)], 1, [39, 40], [[39, 40, 45]]⟩,
  ⟨[(3, 5)], 1, [7, 8], [[7, 8, 47]]⟩,
  ⟨[(3, 6)], 2, [6, 10], [[6, 7, 11], [10, 11, 40]]⟩,
  ⟨[(0, 5), (3, 6)], 2, [3], [[3, 5, 8]]⟩,
  ⟨[(3, 5)], 1, [12, 41], [[10, 12, 41]]⟩,
  ⟨[(5, 6)], 1, [9, 14], [[9, 12, 14]]⟩,
  ⟨[], 1, [13, 17], [[13, 14, 17]]⟩,
  ⟨[(5, 7)], 2, [16, 38], [[38, 41, 44], [16, 17, 44]]⟩,
  ⟨[(4, 8)], 1, [27, 29], [[27, 29, 39]]⟩,
  ⟨[(8, 9)], 1, [28, 36], [[27, 28, 36]]⟩,
  ⟨[(4, 9)], 2, [42, 43], [[36, 37, 42], [37, 38, 43]]⟩,
  ⟨[(1, 9), (8, 10)], 2, [26, 30], [[30, 31, 33], [26, 29, 31]]⟩,
  ⟨[(7, 9), (8, 10)], 2, [15, 19], [[19, 20, 43], [15, 16, 20]]⟩,
  ⟨[(1, 9)], 2, [18, 22], [[22, 23, 42], [18, 19, 23]]⟩,
  ⟨[(4, 9)], 2, [21, 24], [[21, 22, 25], [24, 25, 28]]⟩,
  ⟨[(0, 2), (1, 3), (3, 6), (4, 5), (5, 6), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 1097, 4497993, 565833, 74313, 556048969, 137, 33, 4169],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [24], [], [], [], [17], [], [], [18], [], [], [15], [], [], [14, 15], [], [], [5], [], [], [3], [], [0], [], [0, 1, 2, 3, 4, 5, 8, 9, 10, 12, 13, 14, 15, 16], [0, 1], [], [], [7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [6, 7], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [23, 24], [2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16], [4, 5, 9, 12, 13, 14, 15, 16], [12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16], [18, 19], [16], [2, 3], [4, 5], [13, 14, 15], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [17, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1781


open D1781
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1781
namespace Bench.D1805
namespace D1805
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 13), (1, 18), (2, 3), (2, 13), (3, 4), (3, 13), (3, 19), (4, 5), (4, 16), (4, 19), (5, 6), (5, 16), (5, 20), (6, 7), (6, 20), (7, 8), (7, 14), (7, 20), (8, 9), (8, 12), (8, 14), (9, 10), (9, 12), (9, 15), (10, 11), (10, 15), (11, 15), (11, 17), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 19), (13, 17), (13, 18), (13, 19), (14, 16), (14, 20), (15, 17), (16, 19), (16, 20), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [25, 27, 29], [[25, 27, 29]]⟩,
  ⟨[(1, 2)], 1, [26, 35], [[26, 27, 35]]⟩,
  ⟨[], 1, [37, 44], [[35, 37, 44]]⟩,
  ⟨[(1, 3)], 2, [28, 31], [[30, 31, 44], [28, 29, 30]]⟩,
  ⟨[], 1, [32, 47], [[31, 32, 47]]⟩,
  ⟨[(1, 4)], 2, [33, 40], [[33, 37, 39], [39, 40, 47]]⟩,
  ⟨[(1, 5)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(1, 4)], 2, [0, 4], [[4, 5, 40], [0, 2, 5]]⟩,
  ⟨[(2, 5)], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[], 1, [24, 34], [[23, 24, 34]]⟩,
  ⟨[(1, 7)], 1, [38, 41], [[33, 38, 41]]⟩,
  ⟨[(1, 8)], 2, [42, 45], [[34, 36, 42], [36, 38, 45]]⟩,
  ⟨[(7, 8)], 1, [43, 46], [[42, 43, 46]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 46]]⟩,
  ⟨[(7, 10)], 2, [11, 13], [[11, 12, 15], [12, 13, 45]]⟩,
  ⟨[(1, 9)], 2, [8, 9], [[9, 10, 41], [8, 10, 13]]⟩,
  ⟨[(6, 9), (8, 10)], 2, [19, 21], [[20, 21, 43], [19, 20, 24]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(7, 9), (8, 10)], 2, [14, 17], [[17, 18, 21], [14, 16, 18]]⟩,
  ⟨[(0, 4), (1, 7), (2, 8), (3, 6), (4, 7), (5, 9), (6, 10), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9062729, 17, 1198409, 139086153, 4425, 2454341961, 4, 1097, 67913],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [18], [], [2], [], [2, 3], [], [], [], [7], [], [8], [], [], [1], [], [], [0, 1], [], [], [5], [], [16], [], [], [27], [24, 27], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [5, 15], [16, 26], [0, 1, 4, 5, 8, 10, 11, 12, 15], [16, 23, 24, 25, 26, 27], [0, 1, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 23, 24, 25, 26, 27], [17, 18], [2, 3, 6], [0, 1, 4, 8, 10, 11], [0, 1, 4], [23, 24, 27], [7, 9], [8, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1805


open D1805
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1805
namespace Bench.D1811
namespace D1811
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 12), (1, 19), (1, 20), (2, 3), (2, 14), (2, 19), (3, 4), (3, 14), (4, 5), (4, 14), (4, 16), (5, 6), (5, 15), (5, 16), (6, 7), (6, 15), (6, 18), (7, 8), (7, 18), (8, 9), (8, 17), (8, 18), (9, 10), (9, 13), (9, 17), (10, 11), (10, 13), (11, 13), (11, 20), (12, 13), (12, 16), (12, 19), (12, 20), (13, 15), (13, 16), (13, 17), (13, 20), (14, 16), (14, 19), (15, 16), (15, 17), (15, 18), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[], 1, [31, 40], [[31, 32, 40]]⟩,
  ⟨[], 1, [33, 36], [[33, 36, 40]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[0, 2, 6], [4, 6, 36]]⟩,
  ⟨[(0, 3)], 1, [34, 38], [[33, 34, 38]]⟩,
  ⟨[], 1, [37, 43], [[37, 38, 43]]⟩,
  ⟨[(4, 5)], 1, [39, 44], [[37, 39, 44]]⟩,
  ⟨[], 1, [45, 47], [[44, 45, 47]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 47]]⟩,
  ⟨[(5, 8)], 2, [23, 27], [[23, 24, 28], [27, 28, 39]]⟩,
  ⟨[(6, 8)], 1, [19, 20], [[19, 20, 45]]⟩,
  ⟨[(5, 8)], 2, [18, 21], [[18, 20, 22], [21, 22, 25]]⟩,
  ⟨[(0, 8), (3, 9)], 2, [5, 46], [[34, 35, 46], [4, 5, 35]]⟩,
  ⟨[(4, 8), (5, 9)], 2, [15, 17], [[15, 16, 19], [16, 17, 43]]⟩,
  ⟨[(1, 8), (6, 9)], 2, [26, 29], [[29, 30, 31], [26, 27, 30]]⟩,
  ⟨[(5, 9)], 1, [41, 42], [[41, 42, 46]]⟩,
  ⟨[(4, 9)], 2, [3, 8], [[8, 9, 42], [3, 5, 9]]⟩,
  ⟨[(4, 9), (6, 10)], 2, [12, 13], [[12, 14, 17], [13, 14, 41]]⟩,
  ⟨[(6, 9)], 2, [7, 10], [[10, 11, 13], [7, 8, 11]]⟩,
  ⟨[(0, 2), (1, 4), (2, 9), (3, 10), (4, 6), (5, 6), (6, 9), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 145003657, 265, 70793, 17545, 19174537, 1086601, 33, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [23], [], [], [5], [], [1], [], [0, 1], [], [], [], [2], [], [9], [], [], [13], [], [], [13, 14], [], [], [16], [], [8], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 3, 4, 5, 6, 11, 12], [12], [23, 24], [9, 13, 14, 15, 16, 17, 18, 19, 20], [2, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21], [16, 17], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 3], [4, 5], [2, 10], [9, 13, 14, 15, 18, 19], [9, 15], [0, 1, 3, 4, 5, 6], [13, 14, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1811


open D1811
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1811
namespace Bench.D1814
namespace D1814
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 12), (1, 20), (2, 3), (2, 12), (2, 17), (3, 4), (3, 17), (3, 18), (4, 5), (4, 18), (5, 6), (5, 13), (5, 18), (6, 7), (6, 13), (6, 14), (7, 8), (7, 14), (8, 9), (8, 14), (8, 19), (9, 10), (9, 19), (10, 11), (10, 15), (10, 16), (10, 19), (11, 16), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 20), (13, 14), (13, 17), (13, 18), (14, 15), (14, 19), (15, 16), (15, 19), (16, 20), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [28, 30, 45], [[28, 30, 45]]⟩,
  ⟨[(1, 2)], 1, [25, 26], [[25, 26, 30]]⟩,
  ⟨[], 1, [22, 24], [[22, 24, 26]]⟩,
  ⟨[(1, 3)], 2, [23, 42], [[23, 24, 43], [42, 43, 45]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 42]]⟩,
  ⟨[(0, 4)], 2, [29, 36], [[28, 29, 44], [35, 36, 44]]⟩,
  ⟨[], 1, [38, 46], [[36, 38, 46]]⟩,
  ⟨[(5, 6)], 1, [4, 5], [[4, 5, 38]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(5, 7)], 2, [31], [[31, 32, 46]]⟩,
  ⟨[(4, 6)], 2, [27], [[27, 29, 31]]⟩,
  ⟨[(0, 6)], 1, [33, 39], [[33, 34, 39]]⟩,
  ⟨[(3, 7)], 1, [20, 21], [[20, 21, 23]]⟩,
  ⟨[(3, 7)], 2, [17, 18], [[18, 19, 39], [17, 19, 21]]⟩,
  ⟨[(4, 8)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(6, 8)], 2, [8, 40], [[7, 8, 37], [33, 37, 40]]⟩,
  ⟨[], 1, [41, 47], [[40, 41, 47]]⟩,
  ⟨[(8, 9)], 2, [6, 11], [[10, 11, 47], [6, 8, 10]]⟩,
  ⟨[(4, 9), (8, 10)], 2, [14, 16], [[15, 16, 41], [14, 15, 18]]⟩,
  ⟨[(8, 9)], 2, [9, 12], [[9, 11, 13], [12, 13, 16]]⟩,
  ⟨[(0, 5), (1, 6), (2, 4), (3, 9), (4, 10), (5, 8), (6, 7), (7, 9), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 37449, 545353, 307384905, 575820361, 265, 2121, 17977929, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [17], [], [9], [], [], [5], [], [], [0], [], [], [0, 1], [], [3], [], [], [11], [], [11, 12], [], [], [25], [], [], [], [25, 26], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 21, 22, 23, 24, 25, 26, 27], [7, 9], [17, 18], [3, 10], [0, 1, 2, 4, 5, 6], [0, 1, 2], [11, 12, 23, 24, 25, 26, 27], [11, 12, 23], [20], [25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [4, 5]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1814


open D1814
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1814
noncomputable def D1699seed1_0 := weave 18 Bench.D1699.init Bench.D1701.init
noncomputable def D1699seed1_1 := weave 18 Bench.D1702.init Bench.D1707.init
noncomputable def D1699seed1_2 := weave 18 Bench.D1781.init Bench.D1805.init
noncomputable def D1699seed1_3 := weave 18 Bench.D1811.init Bench.D1814.init
noncomputable def D1699seed2_0 := weave 19 D1699seed1_0 D1699seed1_1
noncomputable def D1699seed2_1 := weave 19 D1699seed1_2 D1699seed1_3
noncomputable def D1699seed3_0 := weave 20 D1699seed2_0 D1699seed2_1
theorem D1699v0 : Verified Wide12x3.dims Wide12x3.wires D1699seed3_0 0 D1699seed3_0 := start _ _ _
theorem D1699ck9 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 9 D1699seed3_0 = true := by decide +kernel
theorem D1699v9 : Verified Wide12x3.dims Wide12x3.wires D1699seed3_0 9 (validMask Wide12x3.dims) := chunk_verified (n:=9) Wide12x3.good Wide12x3.perm D1699v0 D1699ck9
theorem D1699split3_0 : Full Wide12x2.dims Wide12x2.wires D1699seed2_0 9 ∧ Full Wide12x2.dims Wide12x2.wires D1699seed2_1 9 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D1699v9
theorem D1699split2_0 : Full Wide12x1.dims Wide12x1.wires D1699seed1_0 9 ∧ Full Wide12x1.dims Wide12x1.wires D1699seed1_1 9 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1699split3_0.1
theorem D1699split2_1 : Full Wide12x1.dims Wide12x1.wires D1699seed1_2 9 ∧ Full Wide12x1.dims Wide12x1.wires D1699seed1_3 9 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1699split3_0.2
theorem D1699split1_0 : Full gs net Bench.D1699.init 9 ∧ Full gs net Bench.D1701.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1699split2_0.1
theorem D1699split1_1 : Full gs net Bench.D1702.init 9 ∧ Full gs net Bench.D1707.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1699split2_0.2
theorem D1699split1_2 : Full gs net Bench.D1781.init 9 ∧ Full gs net Bench.D1805.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1699split2_1.1
theorem D1699split1_3 : Full gs net Bench.D1811.init 9 ∧ Full gs net Bench.D1814.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1699split2_1.2
theorem Bench.D1699.result : Certified Bench.D1699.D1699.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1699.program_ok routing D1699split1_0.1
#print axioms Bench.D1699.result
theorem Bench.D1701.result : Certified Bench.D1701.D1701.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1701.program_ok routing D1699split1_0.2
#print axioms Bench.D1701.result
theorem Bench.D1702.result : Certified Bench.D1702.D1702.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1702.program_ok routing D1699split1_1.1
#print axioms Bench.D1702.result
theorem Bench.D1707.result : Certified Bench.D1707.D1707.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1707.program_ok routing D1699split1_1.2
#print axioms Bench.D1707.result
theorem Bench.D1781.result : Certified Bench.D1781.D1781.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1781.program_ok routing D1699split1_2.1
#print axioms Bench.D1781.result
theorem Bench.D1805.result : Certified Bench.D1805.D1805.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1805.program_ok routing D1699split1_2.2
#print axioms Bench.D1805.result
theorem Bench.D1811.result : Certified Bench.D1811.D1811.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1811.program_ok routing D1699split1_3.1
#print axioms Bench.D1811.result
theorem Bench.D1814.result : Certified Bench.D1814.D1814.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1814.program_ok routing D1699split1_3.2
#print axioms Bench.D1814.result
