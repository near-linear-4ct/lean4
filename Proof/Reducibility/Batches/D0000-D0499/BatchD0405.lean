import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0405
namespace D0405
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 20), (1, 21), (2, 3), (2, 20), (3, 4), (3, 12), (3, 16), (3, 20), (4, 5), (4, 12), (5, 6), (5, 12), (5, 15), (6, 7), (6, 15), (7, 8), (7, 14), (7, 15), (8, 9), (8, 14), (8, 17), (9, 10), (9, 16), (9, 17), (9, 18), (10, 11), (10, 18), (10, 19), (11, 19), (11, 21), (12, 14), (12, 15), (12, 16), (12, 17), (13, 16), (13, 18), (13, 19), (13, 20), (13, 21), (14, 15), (14, 17), (16, 17), (16, 18), (16, 20), (18, 19), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 33], [[1, 2, 33]]⟩,
  ⟨[], 1, [32, 49], [[32, 33, 49]]⟩,
  ⟨[], 1, [40, 42], [[40, 42, 49]]⟩,
  ⟨[(0, 3)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 3)], 2, [4, 41], [[4, 5, 50], [41, 42, 50]]⟩,
  ⟨[], 1, [38, 47], [[38, 41, 47]]⟩,
  ⟨[(2, 5)], 2, [46, 48], [[38, 39, 46], [39, 40, 48]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 48]]⟩,
  ⟨[(4, 6)], 2, [25, 26], [[25, 28, 30], [26, 28, 46]]⟩,
  ⟨[(2, 6)], 1, [10, 11], [[10, 11, 47]]⟩,
  ⟨[(6, 7)], 1, [9, 36], [[9, 10, 36]]⟩,
  ⟨[(2, 7)], 2, [27, 37], [[36, 37, 45], [26, 27, 45]]⟩,
  ⟨[(3, 7), (6, 8)], 2, [3, 6], [[6, 7, 11], [3, 4, 7]]⟩,
  ⟨[(6, 8)], 1, [34, 44], [[34, 37, 44]]⟩,
  ⟨[(3, 8)], 2, [22, 23], [[23, 24, 44], [22, 24, 27]]⟩,
  ⟨[(1, 8), (4, 9)], 2, [29], [[29, 31, 32]]⟩,
  ⟨[(4, 8)], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[(3, 8)], 2, [21, 35], [[34, 35, 43], [20, 21, 43]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 35]]⟩,
  ⟨[(8, 9)], 2, [14, 17], [[17, 18, 21], [14, 16, 18]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [8, 12], [[8, 9, 13], [12, 13, 15]]⟩,
  ⟨[(1, 7), (2, 6), (3, 9), (4, 10), (5, 6), (6, 8), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 274877908041, 1200457, 69961, 1097, 17453385, 273305929, 2185908553, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [26], [], [13], [], [], [], [12, 13], [], [0], [], [0, 1], [], [], [3], [], [], [2, 3], [], [7], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 16], [10], [], [], [18], [], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [0, 1, 2, 3, 4, 5, 6], [0, 1, 4], [16], [0, 1, 2, 3, 4, 5, 6, 7, 9, 11], [], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 16, 19, 21], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 16, 18, 19, 20, 21, 22], [12, 13, 17, 23], [12, 13, 17, 23, 24, 25, 26], [2, 3, 6], [7, 9], [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 14, 16], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 16, 19], [12, 13, 17], [18, 20], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [24, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0405


open D0405
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0405
namespace Bench.D0407
namespace D0407
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 15), (1, 19), (2, 3), (2, 15), (3, 4), (3, 15), (3, 20), (4, 5), (4, 20), (4, 21), (5, 6), (5, 14), (5, 17), (5, 21), (6, 7), (6, 17), (7, 8), (7, 13), (7, 17), (8, 9), (8, 13), (9, 10), (9, 13), (9, 18), (10, 11), (10, 12), (10, 18), (11, 12), (11, 14), (11, 19), (12, 14), (12, 16), (12, 18), (13, 16), (13, 17), (13, 18), (14, 16), (14, 17), (14, 19), (14, 21), (15, 19), (15, 20), (16, 17), (16, 18), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [40, 41, 46], [[40, 41, 46]]⟩,
  ⟨[], 1, [37, 38], [[37, 38, 46]]⟩,
  ⟨[(2, 3)], 1, [39, 47], [[37, 39, 47]]⟩,
  ⟨[(0, 3)], 2, [34, 36], [[34, 35, 40], [35, 36, 47]]⟩,
  ⟨[(3, 4)], 1, [31, 32], [[31, 32, 34]]⟩,
  ⟨[(3, 5)], 2, [28, 30], [[28, 29, 31], [29, 30, 36]]⟩,
  ⟨[(0, 4)], 2, [25, 26], [[25, 27, 30], [26, 27, 39]]⟩,
  ⟨[(3, 5)], 1, [33, 42], [[32, 33, 42]]⟩,
  ⟨[(1, 6)], 1, [15, 16], [[15, 16, 41]]⟩,
  ⟨[(1, 7)], 2, [17, 49], [[15, 17, 43], [42, 43, 49]]⟩,
  ⟨[(6, 7)], 1, [11, 13], [[11, 13, 17]]⟩,
  ⟨[(6, 7)], 2, [12, 48], [[12, 13, 50], [48, 49, 50]]⟩,
  ⟨[(2, 8)], 1, [21, 22], [[21, 22, 38]]⟩,
  ⟨[(1, 8)], 2, [14, 18], [[18, 19, 22], [14, 16, 19]]⟩,
  ⟨[(5, 9)], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(2, 9)], 1, [44, 45], [[44, 45, 48]]⟩,
  ⟨[(2, 10)], 2, [0, 4], [[4, 5, 44], [0, 2, 5]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [8, 9], [[8, 10, 12], [9, 10, 45]]⟩,
  ⟨[(7, 9)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(1, 9), (3, 10)], 2, [20, 23], [[20, 21, 24], [23, 24, 26]]⟩,
  ⟨[(0, 2), (2, 3), (3, 7), (4, 6), (5, 8), (6, 8), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[580143433, 2378057, 35145, 17, 34939881801, 67913, 143935817, 4, 1097, 8521],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [7], [], [3], [], [2, 3], [], [], [4], [], [], [], [], [15], [], [11], [], [], [10, 11], [], [0], [], [0, 1], [], [], [], [20], [22], [0, 1, 10, 11, 12, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 10, 11, 12, 18, 20, 21, 23, 25, 26, 27, 28, 29], [], [20, 23], [0, 1, 20, 21, 23, 26, 27], [10, 11, 12], [0, 1, 21], [0, 1, 10, 11, 12, 18, 20, 21, 23, 26, 27, 28, 29], [18], [2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 16, 17], [15, 16], [6, 7], [2, 3, 5], [0, 1, 10, 11, 12, 20, 21, 23, 26, 27, 28], [20, 23, 26], [2, 3, 5, 6, 7, 8], [2, 3, 4, 5, 6, 7, 8, 13, 14], [4, 13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0407


open D0407
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0407
namespace Bench.D0418
namespace D0418
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 14), (1, 17), (2, 3), (2, 14), (3, 4), (3, 14), (3, 16), (4, 5), (4, 13), (4, 15), (4, 16), (5, 6), (5, 13), (5, 18), (6, 7), (6, 18), (7, 8), (7, 18), (7, 19), (8, 9), (8, 12), (8, 15), (8, 19), (9, 10), (9, 12), (10, 11), (10, 12), (10, 21), (11, 17), (11, 21), (11, 22), (12, 15), (12, 20), (12, 21), (13, 15), (13, 18), (13, 19), (14, 16), (14, 17), (15, 16), (15, 19), (15, 20), (16, 17), (16, 20), (16, 22), (17, 22), (18, 19), (20, 21), (20, 22), (21, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [43, 45, 47], [[43, 45, 47]]⟩,
  ⟨[(1, 2)], 1, [35, 36], [[35, 36, 45]]⟩,
  ⟨[(1, 3)], 1, [48, 52], [[47, 48, 52]]⟩,
  ⟨[(1, 3)], 2, [37, 53], [[51, 52, 53], [36, 37, 51]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 53]]⟩,
  ⟨[(1, 4)], 2, [32, 46], [[46, 48, 49], [32, 34, 49]]⟩,
  ⟨[(4, 5)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(4, 5)], 2, [4, 41], [[4, 5, 42], [41, 42, 46]]⟩,
  ⟨[(5, 6)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(5, 6)], 2, [6, 10], [[9, 10, 41], [6, 7, 9]]⟩,
  ⟨[(1, 6), (3, 7)], 2, [29, 30], [[29, 31, 33], [30, 31, 37]]⟩,
  ⟨[(2, 7)], 1, [24, 25], [[24, 25, 35]]⟩,
  ⟨[(2, 8)], 2, [23, 27], [[23, 24, 28], [27, 28, 30]]⟩,
  ⟨[(0, 7), (3, 8)], 2, [8, 13], [[8, 10, 14], [13, 14, 43]]⟩,
  ⟨[(2, 8)], 1, [26, 44], [[25, 26, 44]]⟩,
  ⟨[(2, 8)], 2, [12, 40], [[38, 40, 44], [12, 13, 38]]⟩,
  ⟨[(8, 9)], 1, [11, 16], [[11, 12, 16]]⟩,
  ⟨[(8, 9)], 2, [17, 50], [[16, 17, 39], [39, 40, 50]]⟩,
  ⟨[(2, 9)], 2, [20, 21], [[20, 22, 26], [21, 22, 50]]⟩,
  ⟨[(2, 9)], 2, [15, 18], [[15, 17, 19], [18, 19, 21]]⟩,
  ⟨[(0, 4), (1, 5), (2, 5), (3, 7), (4, 8), (5, 9), (6, 10), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18123081, 4425, 17, 8521, 1097, 4, 133449, 4491593, 68737599817, 2291435849, 17860692297],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [], [22], [], [19], [], [18, 19], [], [], [], [], [10], [], [6], [], [], [0], [], [0, 1], [], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [2], [], [12], [], [12, 13], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31], [15], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14], [], [12, 13, 16], [8], [4, 6], [0, 1, 3, 4, 5, 6], [17, 18, 19], [20, 22], [10, 11], [0, 1, 3, 4, 5, 6, 7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 30], [17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 26, 27, 28, 29, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 30, 31], [0, 1, 3], [12, 13, 16, 28], [12, 13, 15, 16, 26, 27, 28], [15, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0418


open D0418
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0418
namespace Bench.D0427
namespace D0427
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 19), (3, 4), (3, 14), (3, 19), (4, 5), (4, 14), (5, 6), (5, 14), (5, 17), (6, 7), (6, 17), (7, 8), (7, 15), (7, 16), (7, 17), (8, 9), (8, 13), (8, 15), (9, 10), (9, 13), (10, 11), (10, 13), (10, 18), (11, 18), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 18), (12, 19), (13, 15), (13, 18), (14, 16), (14, 17), (14, 19), (15, 16), (16, 17), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [23, 24, 38], [[23, 24, 38]]⟩,
  ⟨[], 1, [32, 34], [[32, 34, 38]]⟩,
  ⟨[], 1, [35, 43], [[34, 35, 43]]⟩,
  ⟨[(1, 3)], 2, [18, 20], [[19, 20, 43], [18, 19, 24]]⟩,
  ⟨[], 1, [21, 44], [[20, 21, 44]]⟩,
  ⟨[(1, 4)], 2, [33, 41], [[40, 41, 44], [33, 35, 40]]⟩,
  ⟨[(4, 5)], 1, [37, 42], [[33, 37, 42]]⟩,
  ⟨[(2, 6)], 2, [39, 45], [[36, 37, 45], [32, 36, 39]]⟩,
  ⟨[], 1, [46, 47], [[45, 46, 47]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 47]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(6, 8)], 2, [30], [[30, 31, 46]]⟩,
  ⟨[(5, 7)], 2, [27, 28], [[28, 29, 39], [27, 29, 30]]⟩,
  ⟨[(0, 7)], 2, [22, 25], [[22, 23, 26], [25, 26, 28]]⟩,
  ⟨[(1, 8)], 1, [16, 17], [[16, 17, 21]]⟩,
  ⟨[(4, 8)], 2, [13, 14], [[14, 15, 41], [13, 15, 17]]⟩,
  ⟨[(2, 9)], 1, [9, 10], [[9, 10, 42]]⟩,
  ⟨[(5, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(2, 9), (5, 10)], 2, [8, 11], [[11, 12, 14], [8, 9, 12]]⟩,
  ⟨[(0, 6), (1, 2), (2, 5), (3, 9), (4, 10), (5, 8), (6, 10), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4303694153, 8726857, 585, 600393, 1124681, 35145, 574957897, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [14], [], [2], [], [], [2, 3], [], [1], [], [0, 1], [], [], [6], [], [], [], [6, 7], [], [], [24], [], [8], [], [8, 9], [], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [0, 1, 5, 6, 7, 20, 21, 22, 23, 24, 25, 26, 27], [24, 26, 27], [23, 24, 25, 26, 27], [8, 9, 10, 18], [0, 1, 2, 3, 4, 5, 6, 7, 19, 20, 21, 22, 23, 24, 25, 26, 27], [24, 27], [8, 9, 10], [0, 1, 5, 6, 7, 20, 22], [0, 1, 5], [2, 3, 4], [23], [6, 7, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [14, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0427


open D0427
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0427
namespace Bench.D0428
namespace D0428
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 19), (3, 4), (3, 18), (3, 19), (4, 5), (4, 18), (5, 6), (5, 15), (5, 18), (6, 7), (6, 15), (6, 17), (7, 8), (7, 17), (8, 9), (8, 13), (8, 14), (8, 17), (9, 10), (9, 13), (9, 16), (10, 11), (10, 16), (11, 16), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 19), (12, 20), (13, 14), (13, 16), (14, 15), (14, 17), (15, 17), (15, 18), (15, 19), (16, 20), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [22, 23, 38], [[22, 23, 38]]⟩,
  ⟨[(1, 2)], 1, [24, 41], [[23, 24, 41]]⟩,
  ⟨[], 1, [40, 42], [[40, 41, 42]]⟩,
  ⟨[(1, 4)], 2, [32, 34], [[32, 33, 38], [33, 34, 40]]⟩,
  ⟨[(3, 4)], 1, [35, 39], [[32, 35, 39]]⟩,
  ⟨[(4, 5)], 1, [37, 45], [[35, 37, 45]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 45]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(5, 7)], 1, [36, 47], [[36, 37, 47]]⟩,
  ⟨[(5, 7)], 2, [0, 4], [[4, 5, 47], [0, 2, 5]]⟩,
  ⟨[(3, 7), (5, 8)], 2, [44], [[34, 36, 44]]⟩,
  ⟨[(0, 6), (4, 7)], 2, [21, 27], [[26, 27, 39], [21, 22, 26]]⟩,
  ⟨[(2, 7)], 1, [19, 20], [[19, 20, 24]]⟩,
  ⟨[(1, 7)], 2, [16, 17], [[17, 18, 42], [16, 18, 20]]⟩,
  ⟨[(4, 8)], 1, [43, 46], [[43, 44, 46]]⟩,
  ⟨[(4, 9)], 2, [13, 15], [[14, 15, 43], [13, 14, 17]]⟩,
  ⟨[(0, 8), (2, 9)], 2, [25, 28], [[25, 27, 29], [28, 29, 30]]⟩,
  ⟨[(2, 9)], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(4, 9)], 2, [8, 10], [[8, 9, 12], [9, 10, 46]]⟩,
  ⟨[(5, 9)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(0, 3), (1, 9), (2, 10), (3, 5), (6, 7), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4299761993, 4794697, 8989001, 18761, 136915273, 272713, 585, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [17], [], [1], [], [], [0, 1], [], [2], [], [], [2, 4], [], [8], [], [], [11], [], [], [], [11, 12], [], [14], [], [], [5], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27], [], [23, 27], [8, 10, 11, 12, 23, 24, 25, 26, 27], [13, 14, 22], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 15, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 23, 24, 25, 26, 27], [27], [13, 14], [8, 10, 11, 12, 25, 26], [11, 12, 26], [8, 10], [2, 4, 7], [0, 1, 2, 3, 4, 7, 9], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27], [0, 1, 3], [16, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0428


open D0428
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0428
namespace Bench.D0429
namespace D0429
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 14), (1, 20), (2, 3), (2, 14), (2, 15), (3, 4), (3, 15), (4, 5), (4, 15), (4, 16), (4, 17), (5, 6), (5, 17), (6, 7), (6, 12), (6, 17), (7, 8), (7, 12), (7, 18), (8, 9), (8, 18), (9, 10), (9, 18), (9, 19), (10, 11), (10, 19), (11, 19), (11, 20), (12, 13), (12, 17), (12, 18), (13, 14), (13, 16), (13, 17), (13, 18), (13, 19), (14, 15), (14, 16), (14, 19), (14, 20), (15, 16), (16, 17), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 1, [30, 47], [[30, 31, 47]]⟩,
  ⟨[(0, 2)], 2, [4, 42], [[4, 5, 43], [42, 43, 47]]⟩,
  ⟨[], 1, [35, 39], [[35, 39, 42]]⟩,
  ⟨[], 1, [38, 46], [[38, 39, 46]]⟩,
  ⟨[(3, 5)], 1, [36, 41], [[35, 36, 41]]⟩,
  ⟨[(5, 6)], 1, [37, 45], [[36, 37, 45]]⟩,
  ⟨[(4, 7)], 2, [33, 34], [[32, 34, 38], [32, 33, 37]]⟩,
  ⟨[(6, 7)], 1, [18, 19], [[18, 19, 33]]⟩,
  ⟨[(6, 8)], 2, [17, 22], [[17, 18, 21], [21, 22, 34]]⟩,
  ⟨[(2, 8)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(5, 8)], 2, [8, 44], [[40, 41, 44], [7, 8, 40]]⟩,
  ⟨[(4, 8)], 2, [12, 14], [[12, 13, 44], [13, 14, 45]]⟩,
  ⟨[(6, 8)], 2, [11, 15], [[11, 14, 16], [15, 16, 19]]⟩,
  ⟨[(4, 8), (6, 9)], 2, [6, 9], [[9, 10, 12], [6, 8, 10]]⟩,
  ⟨[(3, 9)], 1, [26, 27], [[26, 27, 46]]⟩,
  ⟨[(2, 10)], 2, [20, 23], [[20, 22, 24], [23, 24, 26]]⟩,
  ⟨[(0, 9), (2, 10)], 2, [25, 28], [[28, 29, 30], [25, 27, 29]]⟩,
  ⟨[(0, 1), (1, 5), (2, 8), (5, 6), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[297545, 4295264841, 17, 265, 8777, 16969, 4360777, 143821385, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [26], [], [13], [], [], [6], [], [5, 6], [], [], [], [7], [], [], [7, 8], [], [14], [], [], [2], [], [2, 3], [], [], [1], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [7, 8, 16], [14, 15], [5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 20], [7, 8, 10, 16, 18, 19], [7, 8, 16, 18], [14, 15, 17], [2, 3, 4, 14, 15, 17, 21], [12, 13], [5, 6, 9, 11, 12, 13], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [23, 26], [5, 6, 9], [10], [2, 3, 4], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0429


open D0429
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0429
namespace Bench.D0431
namespace D0431
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 13), (1, 19), (2, 3), (2, 13), (3, 4), (3, 13), (3, 15), (4, 5), (4, 15), (4, 16), (5, 6), (5, 16), (6, 7), (6, 14), (6, 16), (7, 8), (7, 12), (7, 14), (8, 9), (8, 12), (9, 10), (9, 12), (9, 20), (10, 11), (10, 18), (10, 20), (11, 18), (11, 19), (12, 14), (12, 15), (12, 17), (12, 20), (13, 15), (13, 17), (13, 19), (14, 15), (14, 16), (15, 16), (15, 17), (17, 18), (17, 19), (17, 20), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [28, 29, 47], [[28, 29, 47]]⟩,
  ⟨[], 1, [43, 45], [[43, 45, 47]]⟩,
  ⟨[(1, 3)], 1, [24, 26], [[24, 26, 29]]⟩,
  ⟨[(1, 3)], 2, [25, 34], [[25, 26, 35], [34, 35, 45]]⟩,
  ⟨[(2, 4)], 1, [44, 46], [[43, 44, 46]]⟩,
  ⟨[(0, 4)], 2, [27, 31], [[27, 28, 30], [30, 31, 46]]⟩,
  ⟨[(2, 5)], 1, [33, 42], [[33, 34, 42]]⟩,
  ⟨[(0, 5)], 2, [36, 38], [[37, 38, 44], [36, 37, 42]]⟩,
  ⟨[(2, 6)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(2, 5)], 2, [0, 4], [[4, 5, 38], [0, 2, 5]]⟩,
  ⟨[(2, 6)], 1, [9, 10], [[9, 10, 36]]⟩,
  ⟨[(2, 7)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(0, 7)], 1, [32, 39], [[32, 33, 39]]⟩,
  ⟨[], 1, [40, 41], [[39, 40, 41]]⟩,
  ⟨[(2, 8)], 2, [8, 13], [[8, 10, 12], [12, 13, 41]]⟩,
  ⟨[(7, 9)], 1, [20, 21], [[20, 21, 32]]⟩,
  ⟨[(2, 9)], 2, [16, 18], [[17, 18, 40], [16, 17, 21]]⟩,
  ⟨[(7, 9)], 2, [11, 14], [[11, 13, 15], [14, 15, 18]]⟩,
  ⟨[(2, 9), (3, 10)], 2, [19, 22], [[19, 20, 23], [22, 23, 25]]⟩,
  ⟨[(0, 5), (1, 6), (2, 5), (3, 8), (4, 5), (5, 8), (6, 7), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1132873, 17, 149833, 1097, 8521, 17181002057, 290015561, 4, 71911753],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [15], [], [12], [], [11, 12], [], [], [7], [], [], [2], [], [], [2, 3], [], [], [5], [], [0], [], [0, 1], [], [], [], [25], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6], [2, 3, 4, 5, 6, 7, 8, 9, 10], [], [0, 1, 23], [11, 12, 13], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19], [14, 15], [2, 3, 4, 7, 8, 9], [2, 3, 4], [7, 8], [2, 3, 4, 5, 6, 7, 8, 9, 10, 19], [0, 1, 23, 24, 25, 26, 27], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19], [0, 1, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 22, 23, 24, 25, 26, 27], [25, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0431


open D0431
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0431
namespace Bench.D0432
namespace D0432
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 18), (2, 19), (3, 4), (3, 17), (3, 18), (4, 5), (4, 17), (5, 6), (5, 15), (5, 17), (6, 7), (6, 13), (6, 15), (7, 8), (7, 13), (8, 9), (8, 13), (8, 14), (9, 10), (9, 12), (9, 14), (10, 11), (10, 12), (11, 12), (11, 20), (12, 14), (12, 15), (12, 16), (12, 20), (13, 14), (13, 15), (14, 15), (15, 16), (15, 17), (16, 17), (16, 18), (16, 19), (16, 20), (17, 18), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 4, 8], [[3, 4, 8]]⟩,
  ⟨[(1, 2)], 1, [5, 47], [[4, 5, 47]]⟩,
  ⟨[(1, 3)], 1, [7, 46], [[7, 8, 46]]⟩,
  ⟨[(1, 3)], 2, [42, 44], [[42, 43, 46], [43, 44, 47]]⟩,
  ⟨[(1, 4)], 1, [6, 11], [[6, 7, 11]]⟩,
  ⟨[(3, 4)], 2, [10, 41], [[41, 42, 45], [10, 11, 45]]⟩,
  ⟨[(1, 5)], 1, [34, 35], [[34, 35, 44]]⟩,
  ⟨[(1, 6)], 2, [33, 40], [[33, 34, 39], [39, 40, 41]]⟩,
  ⟨[(2, 6)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(1, 6)], 2, [30], [[30, 31, 35]]⟩,
  ⟨[(2, 6)], 1, [15, 16], [[15, 16, 40]]⟩,
  ⟨[(4, 6)], 2, [9, 12], [[12, 13, 16], [9, 10, 13]]⟩,
  ⟨[(5, 7)], 1, [32, 38], [[32, 33, 38]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 38]]⟩,
  ⟨[(7, 9)], 1, [26, 27], [[26, 27, 32]]⟩,
  ⟨[(8, 9)], 2, [22, 23], [[22, 24, 27], [23, 24, 36]]⟩,
  ⟨[(4, 9), (7, 10)], 2, [14, 18], [[14, 15, 19], [18, 19, 37]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [25, 28], [[28, 29, 30], [25, 26, 29]]⟩,
  ⟨[(7, 9), (8, 10)], 2, [17, 20], [[20, 21, 23], [17, 18, 21]]⟩,
  ⟨[(0, 1), (2, 3), (3, 6), (4, 5), (5, 6), (6, 9), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[72503881, 283209, 17977929, 37449, 17252373065, 1097, 137, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [16], [], [], [27], [], [], [22], [], [12], [], [], [11, 12], [], [], [4], [], [1], [], [0, 1], [], [], [], [6], [], [3], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [6, 8], [0, 1, 4, 5, 6, 7, 8, 9, 10], [], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 7], [4, 5], [0, 1, 4, 5, 7, 9], [0, 1, 4, 5, 6, 7, 8, 9, 10, 17], [11, 12, 13], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 20, 21, 22], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 20, 21, 22, 23, 25, 27], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27], [21, 22], [25, 27], [16, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0432


open D0432
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0432
noncomputable def D0405seed1_0 := weave 18 Bench.D0405.init Bench.D0407.init
noncomputable def D0405seed1_1 := weave 18 Bench.D0418.init Bench.D0427.init
noncomputable def D0405seed1_2 := weave 18 Bench.D0428.init Bench.D0429.init
noncomputable def D0405seed1_3 := weave 18 Bench.D0431.init Bench.D0432.init
noncomputable def D0405seed2_0 := weave 19 D0405seed1_0 D0405seed1_1
noncomputable def D0405seed2_1 := weave 19 D0405seed1_2 D0405seed1_3
noncomputable def D0405seed3_0 := weave 20 D0405seed2_0 D0405seed2_1
theorem D0405v0 : Verified Wide12x3.dims Wide12x3.wires D0405seed3_0 0 D0405seed3_0 := start _ _ _
theorem D0405ck7 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 7 D0405seed3_0 = true := by decide +kernel
theorem D0405v7 : Verified Wide12x3.dims Wide12x3.wires D0405seed3_0 7 (validMask Wide12x3.dims) := chunk_verified (n:=7) Wide12x3.good Wide12x3.perm D0405v0 D0405ck7
theorem D0405split3_0 : Full Wide12x2.dims Wide12x2.wires D0405seed2_0 7 ∧ Full Wide12x2.dims Wide12x2.wires D0405seed2_1 7 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0405v7
theorem D0405split2_0 : Full Wide12x1.dims Wide12x1.wires D0405seed1_0 7 ∧ Full Wide12x1.dims Wide12x1.wires D0405seed1_1 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0405split3_0.1
theorem D0405split2_1 : Full Wide12x1.dims Wide12x1.wires D0405seed1_2 7 ∧ Full Wide12x1.dims Wide12x1.wires D0405seed1_3 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0405split3_0.2
theorem D0405split1_0 : Full gs net Bench.D0405.init 7 ∧ Full gs net Bench.D0407.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0405split2_0.1
theorem D0405split1_1 : Full gs net Bench.D0418.init 7 ∧ Full gs net Bench.D0427.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0405split2_0.2
theorem D0405split1_2 : Full gs net Bench.D0428.init 7 ∧ Full gs net Bench.D0429.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0405split2_1.1
theorem D0405split1_3 : Full gs net Bench.D0431.init 7 ∧ Full gs net Bench.D0432.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0405split2_1.2
theorem Bench.D0405.result : Certified Bench.D0405.D0405.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0405.program_ok routing D0405split1_0.1
#print axioms Bench.D0405.result
theorem Bench.D0407.result : Certified Bench.D0407.D0407.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0407.program_ok routing D0405split1_0.2
#print axioms Bench.D0407.result
theorem Bench.D0418.result : Certified Bench.D0418.D0418.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0418.program_ok routing D0405split1_1.1
#print axioms Bench.D0418.result
theorem Bench.D0427.result : Certified Bench.D0427.D0427.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0427.program_ok routing D0405split1_1.2
#print axioms Bench.D0427.result
theorem Bench.D0428.result : Certified Bench.D0428.D0428.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0428.program_ok routing D0405split1_2.1
#print axioms Bench.D0428.result
theorem Bench.D0429.result : Certified Bench.D0429.D0429.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0429.program_ok routing D0405split1_2.2
#print axioms Bench.D0429.result
theorem Bench.D0431.result : Certified Bench.D0431.D0431.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0431.program_ok routing D0405split1_3.1
#print axioms Bench.D0431.result
theorem Bench.D0432.result : Certified Bench.D0432.D0432.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0432.program_ok routing D0405split1_3.2
#print axioms Bench.D0432.result
