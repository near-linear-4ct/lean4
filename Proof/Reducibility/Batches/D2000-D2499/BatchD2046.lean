import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D2046
namespace D2046
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 20), (1, 21), (2, 3), (2, 20), (3, 4), (3, 16), (3, 20), (4, 5), (4, 16), (5, 6), (5, 15), (5, 16), (6, 7), (6, 15), (7, 8), (7, 14), (7, 15), (8, 9), (8, 14), (8, 18), (9, 10), (9, 18), (10, 11), (10, 13), (10, 18), (11, 13), (11, 19), (11, 21), (12, 13), (12, 14), (12, 16), (12, 17), (12, 19), (13, 14), (13, 18), (13, 19), (14, 15), (14, 16), (14, 18), (15, 16), (16, 17), (16, 20), (17, 19), (17, 20), (17, 21), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 50], [[4, 5, 50]]⟩,
  ⟨[(0, 3)], 1, [30, 49], [[30, 31, 49]]⟩,
  ⟨[(0, 3)], 2, [46, 47], [[47, 48, 50], [46, 48, 49]]⟩,
  ⟨[(0, 4)], 1, [29, 39], [[29, 30, 39]]⟩,
  ⟨[(3, 4)], 2, [32, 35], [[32, 36, 39], [35, 36, 46]]⟩,
  ⟨[(0, 4)], 2, [34, 45], [[34, 35, 44], [44, 45, 47]]⟩,
  ⟨[(0, 5)], 2, [37, 41], [[33, 34, 41], [32, 33, 37]]⟩,
  ⟨[(4, 5)], 1, [38, 42], [[37, 38, 42]]⟩,
  ⟨[(3, 6)], 2, [26, 28], [[27, 28, 38], [26, 27, 29]]⟩,
  ⟨[(3, 6)], 1, [22, 23], [[22, 23, 42]]⟩,
  ⟨[(6, 7)], 1, [18, 19], [[18, 19, 22]]⟩,
  ⟨[(4, 7)], 2, [20, 43], [[19, 20, 40], [40, 41, 43]]⟩,
  ⟨[(3, 7), (6, 8)], 2, [21, 24], [[24, 25, 28], [21, 23, 25]]⟩,
  ⟨[(0, 8)], 1, [9, 10], [[9, 10, 45]]⟩,
  ⟨[(2, 8)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(6, 9)], 1, [14, 15], [[14, 15, 43]]⟩,
  ⟨[(2, 9)], 2, [8, 11], [[11, 12, 15], [8, 9, 12]]⟩,
  ⟨[(2, 9), (3, 10)], 2, [13, 16], [[13, 14, 17], [16, 17, 20]]⟩,
  ⟨[(0, 1), (1, 8), (2, 6), (3, 6), (4, 6), (5, 9), (6, 10), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4448397641, 153430345, 600393, 18761, 585, 38808136009, 8726857, 1160063305, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [28], [], [6], [], [], [5, 6], [], [3], [], [], [2, 3], [], [0], [], [], [0, 1], [], [12], [], [], [9], [], [], [8, 9], [15], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [], [8, 9, 12, 13, 14, 16, 18], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18], [], [15, 21, 23], [8, 9, 12, 13, 14, 16], [8, 9, 14], [15, 23], [0, 1, 10], [0, 1, 2, 3, 4, 10, 11], [12, 13], [2, 3, 4], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19], [5, 6, 7], [15, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 24, 27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28], [27, 28]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2046


open D2046
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2046
namespace Bench.D2047
namespace D2047
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 13), (1, 21), (2, 3), (2, 13), (3, 4), (3, 13), (3, 17), (4, 5), (4, 17), (5, 6), (5, 14), (5, 17), (6, 7), (6, 14), (6, 18), (7, 8), (7, 18), (8, 9), (8, 16), (8, 18), (9, 10), (9, 16), (9, 19), (10, 11), (10, 19), (11, 19), (11, 20), (11, 21), (12, 14), (12, 15), (12, 16), (12, 19), (12, 20), (13, 14), (13, 15), (13, 17), (13, 21), (14, 15), (14, 16), (14, 17), (14, 18), (15, 20), (15, 21), (16, 18), (16, 19), (19, 20), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [32, 33, 41], [[32, 33, 41]]⟩,
  ⟨[(1, 2)], 1, [36, 45], [[33, 36, 45]]⟩,
  ⟨[], 1, [46, 50], [[45, 46, 50]]⟩,
  ⟨[(1, 4)], 2, [37, 40], [[38, 40, 46], [37, 38, 41]]⟩,
  ⟨[(1, 4)], 1, [30, 31], [[30, 31, 50]]⟩,
  ⟨[(2, 5)], 2, [29, 35], [[35, 36, 49], [29, 30, 49]]⟩,
  ⟨[(0, 4)], 2, [42, 48], [[32, 34, 42], [34, 35, 48]]⟩,
  ⟨[(2, 5)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(1, 4)], 2, [0, 4], [[4, 5, 40], [0, 2, 5]]⟩,
  ⟨[(0, 5)], 1, [27, 28], [[27, 28, 29]]⟩,
  ⟨[(2, 5)], 2, [24, 25], [[25, 26, 48], [24, 26, 28]]⟩,
  ⟨[(1, 6)], 1, [44, 47], [[42, 44, 47]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 47]]⟩,
  ⟨[], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[(6, 8)], 2, [16, 17], [[16, 18, 20], [17, 18, 44]]⟩,
  ⟨[(1, 8), (7, 9)], 2, [21], [[21, 22, 25]]⟩,
  ⟨[(3, 8)], 1, [39, 43], [[37, 39, 43]]⟩,
  ⟨[(7, 8)], 2, [13, 15], [[14, 15, 43], [13, 14, 17]]⟩,
  ⟨[(7, 9)], 1, [9, 10], [[9, 10, 39]]⟩,
  ⟨[(7, 9)], 2, [8, 11], [[8, 10, 12], [11, 12, 15]]⟩,
  ⟨[(0, 9), (7, 10)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 4), (1, 9), (2, 10), (3, 4), (4, 7), (5, 8), (6, 9), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4294986057, 17, 18761, 12884920649, 4794697, 1097, 272713, 69806409, 1227434313, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [18], [], [0], [], [0, 1], [], [], [2], [], [], [2, 3], [], [6], [], [], [9], [], [], [9, 11], [], [8], [], [], [15], [15, 16], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [6, 9, 10, 11, 12, 13, 20], [6, 8, 9, 10, 11, 12, 13, 14, 20, 21], [6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23], [0, 1, 2, 3, 4, 5, 7], [0, 1, 2, 3, 4, 5, 7, 26, 29], [0, 1, 4], [17, 18], [29], [6, 9, 10, 11, 12, 13], [2, 3, 5], [6, 10], [6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 28], [0, 1, 2, 3, 4, 5, 7, 17, 18, 25, 26, 29], [9, 11, 12], [8, 14], [15, 16, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2047


open D2047
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2047
namespace Bench.D2287
namespace D2287
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 17), (1, 21), (2, 3), (2, 16), (2, 17), (3, 4), (3, 16), (4, 5), (4, 12), (4, 16), (5, 6), (5, 12), (6, 7), (6, 12), (6, 13), (7, 8), (7, 13), (8, 9), (8, 13), (8, 15), (9, 10), (9, 15), (9, 18), (10, 11), (10, 18), (11, 18), (11, 19), (11, 20), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 15), (14, 15), (14, 17), (14, 19), (14, 20), (15, 18), (15, 20), (16, 17), (17, 19), (17, 21), (18, 20), (19, 20), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [43, 44, 48], [[43, 44, 48]]⟩,
  ⟨[], 1, [29, 31], [[29, 31, 48]]⟩,
  ⟨[], 1, [30, 49], [[30, 31, 49]]⟩,
  ⟨[(1, 3)], 2, [39, 41], [[39, 42, 44], [41, 42, 49]]⟩,
  ⟨[(1, 4)], 1, [32, 50], [[30, 32, 50]]⟩,
  ⟨[(4, 5)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(4, 5)], 2, [4, 46], [[46, 47, 50], [4, 5, 47]]⟩,
  ⟨[(1, 5)], 2, [40], [[40, 41, 46]]⟩,
  ⟨[(3, 4)], 2, [35, 37], [[34, 35, 39], [34, 37, 40]]⟩,
  ⟨[(0, 5)], 1, [25, 26], [[25, 26, 43]]⟩,
  ⟨[(5, 6)], 1, [21, 23], [[21, 23, 25]]⟩,
  ⟨[(4, 6)], 2, [22, 33], [[22, 23, 38], [33, 35, 38]]⟩,
  ⟨[(2, 6), (5, 7)], 2, [24, 27], [[27, 28, 29], [24, 26, 28]]⟩,
  ⟨[(1, 7)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(0, 7)], 2, [7, 36], [[36, 37, 45], [7, 8, 45]]⟩,
  ⟨[(7, 8)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(7, 8)], 2, [9, 12], [[9, 10, 13], [12, 13, 36]]⟩,
  ⟨[], 1, [11, 15], [[11, 12, 15]]⟩,
  ⟨[(5, 9)], 2, [14, 18], [[14, 15, 17], [17, 18, 33]]⟩,
  ⟨[(2, 9)], 2, [16, 19], [[19, 20, 22], [16, 18, 20]]⟩,
  ⟨[(0, 3), (1, 3), (2, 7), (3, 8), (4, 5), (5, 7), (6, 9), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 281161, 17179873865, 8997449, 137, 17, 69814857, 1227442761, 2301184585, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [22], [], [], [10], [], [7], [], [], [5, 7], [], [4], [], [2, 4], [], [], [1], [], [0, 1], [], [], [15], [], [], [12], [11, 12], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29], [2, 3, 4], [], [0, 1, 2, 3, 4, 13, 14], [5, 6, 7], [5, 6, 7, 8, 9, 10], [0, 1, 13], [0, 1, 2, 3, 4, 13, 14, 17], [5, 6, 7, 8, 9, 10, 18], [0, 1, 2, 3, 4, 11, 12, 13, 14, 15, 16, 17, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 11, 12, 13, 14, 15, 16, 17, 25, 28, 29], [15, 16], [11, 12, 15, 16, 28, 29], [9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 25, 26, 27, 28, 29], [21, 22], [11, 12, 28], [27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2287


open D2287
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2287
namespace Bench.D2288
namespace D2288
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 13), (1, 20), (2, 3), (2, 13), (3, 4), (3, 13), (3, 14), (4, 5), (4, 14), (5, 6), (5, 12), (5, 14), (6, 7), (6, 12), (7, 8), (7, 12), (7, 16), (8, 9), (8, 16), (8, 21), (9, 10), (9, 21), (10, 11), (10, 17), (10, 18), (10, 19), (10, 21), (11, 17), (11, 20), (12, 14), (12, 16), (13, 14), (13, 15), (13, 17), (13, 18), (13, 20), (14, 15), (14, 16), (15, 16), (15, 18), (15, 19), (16, 19), (16, 21), (17, 18), (17, 20), (18, 19), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [28, 29, 49], [[28, 29, 49]]⟩,
  ⟨[(1, 2)], 1, [30, 50], [[29, 30, 50]]⟩,
  ⟨[], 1, [45, 46], [[45, 46, 50]]⟩,
  ⟨[(1, 4)], 2, [42, 43], [[42, 44, 45], [43, 44, 49]]⟩,
  ⟨[(0, 4)], 1, [27, 47], [[27, 28, 47]]⟩,
  ⟨[], 1, [37, 38], [[37, 38, 47]]⟩,
  ⟨[(4, 6)], 1, [26, 31], [[26, 27, 31]]⟩,
  ⟨[(5, 6)], 2, [32, 39], [[31, 32, 48], [37, 39, 48]]⟩,
  ⟨[(0, 6), (4, 7)], 2, [36], [[36, 38, 43]]⟩,
  ⟨[(3, 5)], 2, [35, 41], [[40, 41, 42], [35, 36, 40]]⟩,
  ⟨[(0, 6)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(4, 5)], 2, [0, 4], [[4, 5, 39], [0, 2, 5]]⟩,
  ⟨[(1, 6)], 1, [22, 23], [[22, 23, 46]]⟩,
  ⟨[(2, 6)], 2, [21, 24], [[24, 25, 30], [21, 23, 25]]⟩,
  ⟨[(2, 7)], 1, [18, 20], [[18, 20, 22]]⟩,
  ⟨[(0, 7)], 2, [19, 33], [[19, 20, 34], [33, 34, 41]]⟩,
  ⟨[(7, 8)], 1, [16, 17], [[16, 17, 19]]⟩,
  ⟨[(7, 8)], 2, [13, 15], [[13, 14, 17], [14, 15, 33]]⟩,
  ⟨[(1, 9)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(4, 9)], 2, [6, 10], [[6, 7, 9], [9, 10, 35]]⟩,
  ⟨[(1, 9)], 2, [8, 11], [[8, 10, 12], [11, 12, 15]]⟩,
  ⟨[(0, 5), (1, 4), (2, 4), (3, 9), (4, 10), (5, 8), (6, 7), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 17, 1097, 68719476753, 1124681, 153430345, 287648073, 556083529, 4, 8726857],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [15], [], [4], [], [2, 4], [], [], [0], [], [], [0, 1], [], [5], [], [5, 7], [], [], [10], [], [], [12], [], [], [], [], [11, 12], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 6], [5, 7, 8], [2, 3, 4], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 25, 26, 27, 28, 29], [14, 15], [2, 3, 4, 18], [0, 1, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 25, 27, 28], [10, 11, 12, 13, 27, 28], [10, 13], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 23, 24, 25, 26, 27, 28, 29], [29], [11, 12, 28]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2288


open D2288
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2288
namespace Bench.D2289
namespace D2289
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 16), (1, 2), (1, 16), (1, 19), (2, 3), (2, 19), (2, 21), (3, 4), (3, 21), (4, 5), (4, 15), (4, 21), (5, 6), (5, 15), (5, 20), (6, 7), (6, 13), (6, 20), (7, 8), (7, 13), (8, 9), (8, 12), (8, 13), (8, 17), (9, 10), (9, 17), (9, 18), (10, 11), (10, 18), (11, 16), (11, 18), (12, 13), (12, 14), (12, 17), (12, 20), (13, 20), (14, 17), (14, 18), (14, 19), (14, 20), (15, 19), (15, 20), (15, 21), (16, 18), (16, 19), (17, 18), (18, 19), (19, 20), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[], 1, [5, 46], [[4, 5, 46]]⟩,
  ⟨[(0, 2)], 2, [32, 48], [[31, 32, 45], [45, 46, 48]]⟩,
  ⟨[], 1, [39, 40], [[39, 40, 48]]⟩,
  ⟨[], 1, [41, 49], [[40, 41, 49]]⟩,
  ⟨[(4, 5)], 1, [34, 36], [[34, 36, 41]]⟩,
  ⟨[(3, 6)], 2, [35, 47], [[34, 35, 38], [38, 39, 47]]⟩,
  ⟨[(5, 6)], 1, [23, 25], [[23, 25, 35]]⟩,
  ⟨[(3, 7)], 2, [24, 37], [[23, 24, 33], [33, 36, 37]]⟩,
  ⟨[(3, 6), (5, 7)], 2, [22, 28], [[27, 28, 47], [22, 25, 27]]⟩,
  ⟨[(5, 7)], 1, [18, 19], [[18, 19, 37]]⟩,
  ⟨[(3, 8)], 2, [17, 20], [[17, 18, 21], [20, 21, 24]]⟩,
  ⟨[(2, 7), (5, 8)], 2, [26, 29], [[26, 28, 30], [29, 30, 32]]⟩,
  ⟨[(4, 8)], 1, [42, 43], [[42, 43, 49]]⟩,
  ⟨[(3, 8)], 2, [14, 15], [[15, 16, 43], [14, 16, 19]]⟩,
  ⟨[(3, 9)], 1, [44, 50], [[42, 44, 50]]⟩,
  ⟨[(0, 9)], 2, [3, 8], [[3, 5, 7], [7, 8, 50]]⟩,
  ⟨[(0, 9), (3, 10)], 2, [11, 13], [[12, 13, 44], [11, 12, 15]]⟩,
  ⟨[(3, 9)], 2, [6, 9], [[9, 10, 13], [6, 8, 10]]⟩,
  ⟨[(0, 1), (2, 9), (3, 10), (4, 10), (5, 8), (6, 9), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9587273, 281161, 17189456457, 4681, 4, 34753097, 273828425, 33, 68169, 265],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [28], [], [], [4], [], [], [1], [], [], [0, 1], [], [3], [], [], [], [8], [], [12], [], [], [12, 13], [], [], [16], [], [], [10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [10, 11], [12, 13, 17], [], [19], [8, 12, 13, 14, 17, 18], [8, 14], [19, 20], [15, 16, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 17, 18, 22, 23], [8, 12, 13, 14, 17, 18, 22], [0, 1, 2, 4, 5, 6], [3, 7], [0, 1, 2], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28], [27, 28], [15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 9], [4, 5]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2289


open D2289
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2289
namespace Bench.D2290
namespace D2290
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 15), (1, 17), (2, 3), (2, 15), (3, 4), (3, 12), (3, 15), (4, 5), (4, 12), (4, 16), (5, 6), (5, 16), (6, 7), (6, 16), (6, 18), (7, 8), (7, 18), (7, 19), (8, 9), (8, 19), (9, 10), (9, 19), (9, 20), (10, 11), (10, 13), (10, 20), (10, 21), (11, 17), (11, 21), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 18), (13, 20), (13, 21), (14, 17), (14, 18), (14, 21), (15, 17), (16, 18), (17, 21), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 41, 44], [[38, 41, 44]]⟩,
  ⟨[(1, 2)], 1, [28, 30], [[28, 30, 41]]⟩,
  ⟨[], 1, [27, 32], [[27, 30, 32]]⟩,
  ⟨[(1, 3)], 2, [31, 42], [[42, 44, 47], [31, 32, 47]]⟩,
  ⟨[(0, 4)], 1, [39, 43], [[38, 39, 43]]⟩,
  ⟨[(2, 5)], 2, [29, 49], [[39, 40, 49], [28, 29, 40]]⟩,
  ⟨[(4, 5)], 1, [24, 26], [[24, 26, 29]]⟩,
  ⟨[(4, 5)], 2, [25, 48], [[48, 49, 50], [25, 26, 50]]⟩,
  ⟨[(0, 5), (2, 6)], 2, [36, 37], [[33, 37, 43], [33, 36, 42]]⟩,
  ⟨[], 1, [35, 46], [[35, 37, 46]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 46]]⟩,
  ⟨[(2, 7)], 2, [16, 21], [[16, 18, 20], [20, 21, 48]]⟩,
  ⟨[(3, 8)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(5, 8)], 1, [34, 45], [[34, 36, 45]]⟩,
  ⟨[(5, 8)], 2, [0, 4], [[4, 5, 45], [0, 2, 5]]⟩,
  ⟨[(0, 8), (3, 9)], 2, [19, 22], [[19, 21, 23], [22, 23, 25]]⟩,
  ⟨[(5, 9)], 1, [9, 10], [[9, 10, 34]]⟩,
  ⟨[(6, 10)], 2, [8, 13], [[8, 9, 12], [12, 13, 35]]⟩,
  ⟨[(3, 9), (6, 10)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(2, 9), (6, 10)], 2, [11, 14], [[14, 15, 17], [11, 13, 15]]⟩,
  ⟨[(1, 2), (2, 6), (4, 9), (5, 10), (6, 7), (7, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 290015561, 8589935177, 17, 8521, 4, 280905, 2181449, 71911753, 1095321929],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [10], [], [2], [], [], [2, 3], [], [4], [], [], [1], [], [0, 1], [], [], [13], [], [], [7], [], [7, 8], [], [], [], [21], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [27], [], [2, 3, 6], [4, 5], [2, 3, 6, 9, 10, 11], [0, 1, 4, 5, 15, 16], [0, 1, 4, 5, 7, 8, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24], [7, 8, 13, 14, 19, 20, 21, 22, 23], [21, 23], [28], [2, 3, 6, 9, 10, 11, 18], [0, 1, 4, 5, 15, 16, 17], [0, 1, 4, 5, 7, 8, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 28, 29], [9, 10], [0, 1, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29], [13, 14], [7, 8, 13, 14, 19, 20], [7, 8, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2290


open D2290
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2290
namespace Bench.D2372
namespace D2372
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 14), (1, 2), (1, 14), (1, 16), (2, 3), (2, 16), (3, 4), (3, 16), (3, 20), (4, 5), (4, 17), (4, 20), (5, 6), (5, 17), (5, 19), (6, 7), (6, 19), (6, 21), (7, 8), (7, 21), (7, 22), (8, 9), (8, 13), (8, 22), (9, 10), (9, 13), (10, 11), (10, 12), (10, 13), (11, 12), (11, 14), (12, 13), (12, 14), (12, 15), (12, 16), (12, 18), (12, 19), (13, 15), (13, 22), (14, 16), (15, 19), (15, 21), (15, 22), (16, 18), (16, 20), (17, 18), (17, 19), (17, 20), (18, 19), (18, 20), (19, 21), (21, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [21, 22, 53], [[21, 22, 53]]⟩,
  ⟨[], 1, [43, 44], [[43, 44, 53]]⟩,
  ⟨[], 1, [39, 40], [[39, 40, 44]]⟩,
  ⟨[(1, 3)], 2, [20, 24], [[24, 25, 40], [20, 22, 25]]⟩,
  ⟨[(2, 4)], 1, [42, 52], [[42, 43, 52]]⟩,
  ⟨[(1, 5)], 2, [33, 38], [[35, 38, 42], [33, 35, 39]]⟩,
  ⟨[(4, 5)], 1, [29, 30], [[29, 30, 33]]⟩,
  ⟨[(2, 5)], 2, [23, 26], [[23, 24, 27], [26, 27, 30]]⟩,
  ⟨[(0, 5), (1, 6)], 2, [17, 18], [[18, 19, 52], [17, 19, 21]]⟩,
  ⟨[(2, 6)], 1, [28, 31], [[28, 29, 31]]⟩,
  ⟨[], 1, [32, 34], [[31, 32, 34]]⟩,
  ⟨[(7, 8)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(7, 8)], 2, [5, 36], [[34, 36, 41], [4, 5, 41]]⟩,
  ⟨[(4, 8)], 2, [45, 50], [[36, 37, 45], [37, 38, 50]]⟩,
  ⟨[], 1, [47, 48], [[47, 48, 50]]⟩,
  ⟨[(8, 10)], 2, [46, 49], [[47, 49, 51], [45, 46, 51]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [14, 15], [[15, 16, 48], [14, 16, 18]]⟩,
  ⟨[(8, 9)], 2, [11, 13], [[11, 12, 15], [12, 13, 49]]⟩,
  ⟨[(2, 9)], 2, [8, 9], [[9, 10, 46], [8, 10, 13]]⟩,
  ⟨[(4, 9)], 2, [3, 6], [[3, 5, 7], [6, 7, 9]]⟩,
  ⟨[(0, 7), (1, 9), (2, 10), (3, 4), (4, 10), (5, 8), (6, 8), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[613566793, 17975625, 4, 34973305161, 33, 4425, 138052520265, 67913, 1097, 543049, 4344137],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [15], [], [], [0], [], [0, 1], [], [], [], [3], [], [4], [], [], [7], [], [], [20], [], [], [], [28], [], [21], [], [], [21, 22], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [7, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [21, 22, 23, 25], [27, 28], [14, 15], [7, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31], [20, 21, 22, 23, 25, 27, 28, 29, 30, 31], [21, 22, 23, 25, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 2], [4, 6, 7, 10, 12, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [4, 6], [3, 5], [7, 12, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [3, 4, 5, 6, 7, 8, 10, 12, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [7, 19], [20, 31]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2372


open D2372
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2372
namespace Bench.D2668
namespace D2668
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 15), (1, 2), (1, 15), (1, 18), (2, 3), (2, 16), (2, 18), (3, 4), (3, 16), (4, 5), (4, 16), (4, 17), (5, 6), (5, 17), (6, 7), (6, 17), (6, 20), (7, 8), (7, 12), (7, 20), (8, 9), (8, 12), (8, 13), (9, 10), (9, 13), (9, 19), (10, 11), (10, 19), (10, 21), (11, 15), (11, 21), (12, 13), (12, 18), (12, 20), (13, 14), (13, 18), (13, 19), (14, 15), (14, 18), (14, 19), (14, 21), (15, 18), (15, 21), (16, 17), (16, 18), (17, 18), (17, 20), (18, 20), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [28, 30, 32], [[28, 30, 32]]⟩,
  ⟨[], 1, [31, 44], [[31, 32, 44]]⟩,
  ⟨[], 1, [39, 42], [[39, 42, 44]]⟩,
  ⟨[(1, 3)], 2, [29, 41], [[41, 42, 50], [29, 30, 50]]⟩,
  ⟨[(2, 4)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(1, 4)], 2, [5, 40], [[4, 5, 43], [39, 40, 43]]⟩,
  ⟨[(2, 4)], 2, [37, 38], [[36, 37, 40], [36, 38, 41]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 38]]⟩,
  ⟨[(5, 6)], 1, [22, 24], [[22, 24, 26]]⟩,
  ⟨[(4, 6)], 2, [23, 34], [[23, 24, 33], [33, 34, 37]]⟩,
  ⟨[(3, 6), (5, 7)], 2, [25], [[25, 27, 29]]⟩,
  ⟨[(5, 6)], 1, [35, 49], [[34, 35, 49]]⟩,
  ⟨[(3, 7)], 2, [19, 21], [[19, 20, 23], [20, 21, 35]]⟩,
  ⟨[], 1, [16, 18], [[16, 18, 21]]⟩,
  ⟨[(3, 7)], 2, [17, 47], [[17, 18, 48], [47, 48, 49]]⟩,
  ⟨[], 1, [45, 46], [[45, 46, 47]]⟩,
  ⟨[(2, 8)], 2, [3, 7], [[7, 8, 46], [3, 5, 8]]⟩,
  ⟨[(2, 9)], 1, [12, 13], [[12, 13, 45]]⟩,
  ⟨[(2, 10)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [11, 14], [[14, 15, 17], [11, 13, 15]]⟩,
  ⟨[(0, 1), (1, 8), (3, 7), (4, 9), (5, 10), (6, 7), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1133129, 17386057, 68736862793, 4, 137, 8777, 33, 139020873, 281161, 1112099401],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [23], [], [], [], [6], [], [3], [], [2, 3], [], [], [1], [], [0, 1], [], [], [], [10], [], [11], [], [], [17], [], [], [14], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29], [29], [11, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13], [10, 12], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19], [17, 18, 20], [14, 17, 18, 20, 25, 26], [21, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27], [2, 3, 4], [5, 6], [2, 3, 4, 5, 6, 7], [0, 1, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [14, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2668


open D2668
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2668
noncomputable def D2046seed1_0 := weave 18 Bench.D2046.init Bench.D2047.init
noncomputable def D2046seed1_1 := weave 18 Bench.D2287.init Bench.D2288.init
noncomputable def D2046seed1_2 := weave 18 Bench.D2289.init Bench.D2290.init
noncomputable def D2046seed1_3 := weave 18 Bench.D2372.init Bench.D2668.init
noncomputable def D2046seed2_0 := weave 19 D2046seed1_0 D2046seed1_1
noncomputable def D2046seed2_1 := weave 19 D2046seed1_2 D2046seed1_3
noncomputable def D2046seed3_0 := weave 20 D2046seed2_0 D2046seed2_1
theorem D2046v0 : Verified Wide12x3.dims Wide12x3.wires D2046seed3_0 0 D2046seed3_0 := start _ _ _
theorem D2046ck6 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 6 D2046seed3_0 = true := by decide +kernel
theorem D2046v6 : Verified Wide12x3.dims Wide12x3.wires D2046seed3_0 6 (validMask Wide12x3.dims) := chunk_verified (n:=6) Wide12x3.good Wide12x3.perm D2046v0 D2046ck6
theorem D2046split3_0 : Full Wide12x2.dims Wide12x2.wires D2046seed2_0 6 ∧ Full Wide12x2.dims Wide12x2.wires D2046seed2_1 6 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D2046v6
theorem D2046split2_0 : Full Wide12x1.dims Wide12x1.wires D2046seed1_0 6 ∧ Full Wide12x1.dims Wide12x1.wires D2046seed1_1 6 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2046split3_0.1
theorem D2046split2_1 : Full Wide12x1.dims Wide12x1.wires D2046seed1_2 6 ∧ Full Wide12x1.dims Wide12x1.wires D2046seed1_3 6 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2046split3_0.2
theorem D2046split1_0 : Full gs net Bench.D2046.init 6 ∧ Full gs net Bench.D2047.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2046split2_0.1
theorem D2046split1_1 : Full gs net Bench.D2287.init 6 ∧ Full gs net Bench.D2288.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2046split2_0.2
theorem D2046split1_2 : Full gs net Bench.D2289.init 6 ∧ Full gs net Bench.D2290.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2046split2_1.1
theorem D2046split1_3 : Full gs net Bench.D2372.init 6 ∧ Full gs net Bench.D2668.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2046split2_1.2
theorem Bench.D2046.result : Certified Bench.D2046.D2046.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2046.program_ok routing D2046split1_0.1
#print axioms Bench.D2046.result
theorem Bench.D2047.result : Certified Bench.D2047.D2047.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2047.program_ok routing D2046split1_0.2
#print axioms Bench.D2047.result
theorem Bench.D2287.result : Certified Bench.D2287.D2287.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2287.program_ok routing D2046split1_1.1
#print axioms Bench.D2287.result
theorem Bench.D2288.result : Certified Bench.D2288.D2288.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2288.program_ok routing D2046split1_1.2
#print axioms Bench.D2288.result
theorem Bench.D2289.result : Certified Bench.D2289.D2289.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2289.program_ok routing D2046split1_2.1
#print axioms Bench.D2289.result
theorem Bench.D2290.result : Certified Bench.D2290.D2290.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2290.program_ok routing D2046split1_2.2
#print axioms Bench.D2290.result
theorem Bench.D2372.result : Certified Bench.D2372.D2372.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2372.program_ok routing D2046split1_3.1
#print axioms Bench.D2372.result
theorem Bench.D2668.result : Certified Bench.D2668.D2668.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2668.program_ok routing D2046split1_3.2
#print axioms Bench.D2668.result
