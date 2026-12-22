import Wide12x2
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D2373
namespace D2373
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 13), (1, 17), (2, 3), (2, 13), (3, 4), (3, 13), (3, 18), (4, 5), (4, 18), (4, 20), (5, 6), (5, 19), (5, 20), (6, 7), (6, 19), (6, 22), (7, 8), (7, 22), (8, 9), (8, 21), (8, 22), (9, 10), (9, 15), (9, 21), (10, 11), (10, 12), (10, 15), (11, 12), (11, 17), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 19), (13, 14), (13, 17), (13, 18), (14, 18), (14, 19), (14, 20), (15, 16), (15, 21), (16, 19), (16, 21), (16, 22), (18, 20), (19, 20), (19, 22), (21, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 38, 43], [[34, 38, 43]]⟩,
  ⟨[(0, 2)], 1, [33, 39], [[33, 34, 39]]⟩,
  ⟨[], 1, [41, 42], [[39, 41, 42]]⟩,
  ⟨[(0, 3)], 2, [50, 51], [[43, 44, 51], [42, 44, 50]]⟩,
  ⟨[(2, 4)], 1, [37, 40], [[33, 37, 40]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 40]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(4, 6)], 2, [31], [[31, 32, 37]]⟩,
  ⟨[(5, 6)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(0, 6)], 2, [6, 10], [[6, 7, 9], [9, 10, 41]]⟩,
  ⟨[(1, 7)], 1, [36, 47], [[36, 38, 47]]⟩,
  ⟨[(5, 8)], 1, [28, 29], [[28, 29, 31]]⟩,
  ⟨[(7, 8)], 2, [30, 45], [[29, 30, 35], [35, 36, 45]]⟩,
  ⟨[(1, 8), (3, 9)], 2, [8, 13], [[8, 10, 12], [12, 13, 50]]⟩,
  ⟨[(3, 9)], 1, [46, 48], [[45, 46, 48]]⟩,
  ⟨[(1, 10)], 2, [25, 27], [[26, 27, 46], [25, 26, 30]]⟩,
  ⟨[(1, 9), (5, 10)], 2, [52, 53], [[48, 49, 53], [47, 49, 52]]⟩,
  ⟨[(2, 9), (3, 10)], 2, [11, 15], [[15, 16, 51], [11, 13, 16]]⟩,
  ⟨[(2, 9)], 2, [14, 19], [[18, 19, 52], [14, 15, 18]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [22, 24], [[22, 23, 27], [23, 24, 53]]⟩,
  ⟨[(5, 9)], 2, [17, 20], [[17, 19, 21], [20, 21, 24]]⟩,
  ⟨[(0, 4), (1, 4), (2, 6), (3, 8), (4, 6), (5, 8), (6, 9), (7, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[575818057, 17, 17755687241, 72501577, 69295294793, 4, 1097, 35145, 8521, 9587017, 543049],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [], [24], [], [21], [], [19, 21], [], [], [13], [], [], [], [7], [], [5], [], [], [0], [], [], [0, 1], [], [], [2], [], [], [11], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 27, 28, 29, 30, 31], [], [11, 15], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 15, 16, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 27, 28, 29, 31], [24, 25], [19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 27, 28, 31], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 15, 16, 18, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 27, 31], [11, 15, 16], [2, 10], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 15, 16], [2, 10, 11, 12, 15, 16], [0, 1, 2, 3, 8, 10, 11, 12, 15, 16], [13, 14], [6, 7], [4, 5], [0, 1, 3]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2373


open D2373
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2373
namespace Bench.D5218
namespace D5218
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 14), (0, 19), (1, 2), (1, 14), (2, 3), (2, 12), (2, 14), (2, 15), (3, 4), (3, 15), (4, 5), (4, 15), (4, 20), (5, 6), (5, 20), (5, 21), (6, 7), (6, 17), (6, 21), (7, 8), (7, 17), (8, 9), (8, 12), (8, 17), (8, 18), (9, 10), (9, 18), (10, 11), (10, 18), (10, 22), (11, 19), (11, 22), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 18), (13, 19), (13, 22), (14, 19), (15, 16), (15, 20), (16, 17), (16, 20), (16, 21), (17, 21), (18, 22), (19, 22), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [32, 33, 52], [[32, 33, 52]]⟩,
  ⟨[], 1, [42, 43], [[42, 43, 52]]⟩,
  ⟨[(1, 3)], 1, [29, 31], [[29, 31, 33]]⟩,
  ⟨[(1, 3)], 2, [30, 41], [[41, 43, 51], [30, 31, 51]]⟩,
  ⟨[(2, 4)], 1, [40, 44], [[40, 42, 44]]⟩,
  ⟨[(2, 5)], 2, [35, 39], [[34, 35, 40], [34, 39, 41]]⟩,
  ⟨[(0, 5)], 1, [3], [[1, 3, 32]]⟩,
  ⟨[(2, 4)], 2, [2], [[2, 3, 44]]⟩,
  ⟨[(2, 4)], 1, [7, 8], [[7, 8, 35]]⟩,
  ⟨[(2, 4)], 2, [0, 4], [[4, 5, 8], [0, 2, 5]]⟩,
  ⟨[(2, 5)], 1, [9, 36], [[7, 9, 36]]⟩,
  ⟨[], 1, [37, 45], [[36, 37, 45]]⟩,
  ⟨[], 1, [46, 48], [[45, 46, 48]]⟩,
  ⟨[(6, 8)], 1, [38, 47], [[37, 38, 47]]⟩,
  ⟨[(6, 8)], 2, [50, 53], [[47, 49, 50], [48, 49, 53]]⟩,
  ⟨[(0, 8), (6, 9)], 2, [25, 26], [[24, 26, 39], [24, 25, 38]]⟩,
  ⟨[(3, 8)], 2, [23, 27], [[27, 28, 30], [23, 26, 28]]⟩,
  ⟨[(6, 9)], 1, [16, 17], [[16, 17, 53]]⟩,
  ⟨[(7, 10)], 2, [12, 13], [[12, 14, 16], [13, 14, 46]]⟩,
  ⟨[(0, 9), (7, 10)], 2, [15, 19], [[19, 20, 50], [15, 17, 20]]⟩,
  ⟨[(3, 9)], 2, [18, 21], [[21, 22, 25], [18, 19, 22]]⟩,
  ⟨[(5, 9), (7, 10)], 2, [6, 10], [[6, 9, 11], [10, 11, 13]]⟩,
  ⟨[(0, 4), (1, 2), (2, 9), (3, 10), (5, 10), (6, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 17179869329, 4, 529, 137438953617, 562257, 69506129, 8, 17489, 136273, 2292487249],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [], [20], [], [], [19, 20], [], [], [0], [], [0, 1], [], [], [6], [], [], [], [5], [], [3], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18], [2, 3], [], [], [10], [], [9, 10], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31], [29], [], [19, 20, 21], [18], [], [0, 1, 4, 5, 6, 7, 8, 13, 14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18], [19, 20, 21, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 25], [19, 20, 21, 22, 24, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 25, 27, 28], [22], [17, 18], [0, 1, 7], [0, 1, 4, 5, 6, 7, 8, 13, 14, 16, 17, 18], [0, 1, 7, 16, 17, 18], [0, 1, 6, 7, 8, 14, 16, 17, 18], [4, 5], [9, 10, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30], [6, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5218


open D5218
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5218
namespace Bench.D5671
namespace D5671
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 21), (0, 22), (1, 2), (1, 22), (2, 3), (2, 13), (2, 22), (3, 4), (3, 12), (3, 13), (4, 5), (4, 12), (5, 6), (5, 12), (5, 16), (6, 7), (6, 16), (7, 8), (7, 15), (7, 16), (7, 17), (8, 9), (8, 17), (8, 18), (8, 20), (9, 10), (9, 20), (10, 11), (10, 19), (10, 20), (10, 21), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (13, 14), (13, 18), (13, 19), (13, 21), (13, 22), (14, 15), (14, 17), (14, 18), (15, 16), (15, 17), (17, 18), (18, 19), (18, 20), (19, 20), (19, 21), (21, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [40, 41, 52], [[40, 41, 52]]⟩,
  ⟨[], 1, [30, 32], [[30, 32, 52]]⟩,
  ⟨[(2, 3)], 1, [31, 51], [[30, 31, 51]]⟩,
  ⟨[(0, 3)], 2, [39, 50], [[49, 50, 51], [39, 40, 49]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 50]]⟩,
  ⟨[(0, 4)], 2, [23, 27], [[23, 26, 28], [27, 28, 31]]⟩,
  ⟨[(3, 5)], 1, [38, 45], [[38, 39, 45]]⟩,
  ⟨[(0, 5)], 2, [24, 44], [[44, 45, 48], [24, 25, 48]]⟩,
  ⟨[(5, 6)], 1, [19, 22], [[19, 22, 24]]⟩,
  ⟨[(5, 6)], 2, [20, 43], [[20, 22, 47], [43, 44, 47]]⟩,
  ⟨[(0, 6)], 2, [34, 36], [[34, 35, 38], [35, 36, 43]]⟩,
  ⟨[(2, 7)], 1, [29, 33], [[29, 32, 33]]⟩,
  ⟨[], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(1, 7)], 2, [3, 42], [[41, 42, 53], [2, 3, 53]]⟩,
  ⟨[(0, 7), (2, 8)], 2, [21, 37], [[36, 37, 46], [20, 21, 46]]⟩,
  ⟨[(6, 8)], 1, [10, 11], [[10, 11, 34]]⟩,
  ⟨[(2, 8)], 2, [6, 8], [[6, 7, 11], [7, 8, 42]]⟩,
  ⟨[(6, 9)], 1, [15, 16], [[15, 16, 37]]⟩,
  ⟨[(7, 9)], 2, [14, 17], [[14, 16, 18], [17, 18, 21]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [9, 12], [[12, 13, 15], [9, 10, 13]]⟩,
  ⟨[(0, 9), (6, 10)], 2, [0, 4], [[0, 3, 5], [4, 5, 8]]⟩,
  ⟨[(0, 9), (1, 10), (2, 8), (3, 9), (4, 6), (5, 8), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1105, 145, 34359739473, 1200721, 70225, 4346449, 34230865, 1217024593, 67785297, 4, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [], [0], [], [], [0, 1], [], [], [7], [], [3], [], [2, 3], [], [], [4], [], [], [4, 5], [], [], [20], [], [], [], [24], [], [], [24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [7, 9], [], [2, 3, 4, 5, 6, 10, 11], [2, 3, 6], [7, 9, 16], [2, 3, 4, 5, 6, 7, 9, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23], [2, 3, 4, 5, 6, 7, 9, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 8, 12, 13], [0, 1, 8], [2, 3, 4, 5, 6, 10, 11, 17], [2, 3, 4, 5, 6, 10, 11, 17, 18, 19], [2, 3, 4, 5, 6, 10, 11, 17, 18, 19, 20, 21, 22], [4, 5, 11], [18], [20, 22], [24, 25, 26, 27, 29], [26], [24, 25, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31], [13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5671


open D5671
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5671
namespace Bench.D7414
namespace D7414
noncomputable def patch : Patch := ⟨12, 11, [(0, 1), (0, 11), (0, 21), (0, 22), (1, 2), (1, 16), (1, 20), (1, 21), (2, 3), (2, 19), (2, 20), (3, 4), (3, 19), (4, 5), (4, 18), (4, 19), (5, 6), (5, 18), (6, 7), (6, 12), (6, 18), (7, 8), (7, 12), (8, 9), (8, 12), (8, 13), (9, 10), (9, 13), (10, 11), (10, 13), (10, 14), (11, 14), (11, 22), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (14, 22), (15, 16), (15, 21), (15, 22), (16, 17), (16, 20), (16, 21), (17, 18), (17, 19), (17, 20), (18, 19), (19, 20), (21, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 37, 45], [[36, 37, 45]]⟩,
  ⟨[(0, 2)], 1, [35, 42], [[35, 36, 42]]⟩,
  ⟨[], 1, [43, 47], [[42, 43, 47]]⟩,
  ⟨[], 1, [5, 7], [[5, 7, 47]]⟩,
  ⟨[(0, 5)], 2, [6, 50], [[5, 6, 46], [45, 46, 50]]⟩,
  ⟨[(0, 5)], 1, [0, 2], [[0, 2, 7]]⟩,
  ⟨[(3, 5)], 2, [3, 44], [[2, 3, 53], [43, 44, 53]]⟩,
  ⟨[(5, 6)], 1, [32], [[1, 3, 32]]⟩,
  ⟨[], 2, [31, 40], [[31, 32, 41], [40, 41, 44]]⟩,
  ⟨[(2, 5)], 2, [34], [[34, 35, 40]]⟩,
  ⟨[(1, 5)], 1, [38, 48], [[37, 38, 48]]⟩,
  ⟨[(0, 5)], 2, [51, 52], [[48, 49, 51], [49, 50, 52]]⟩,
  ⟨[(4, 5)], 2, [4, 9], [[4, 6, 10], [9, 10, 52]]⟩,
  ⟨[(2, 6)], 1, [28, 30], [[28, 30, 31]]⟩,
  ⟨[(1, 6)], 2, [29, 33], [[29, 30, 39], [33, 34, 39]]⟩,
  ⟨[(2, 7)], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(4, 7)], 2, [11, 14], [[11, 12, 15], [14, 15, 51]]⟩,
  ⟨[], 1, [13, 17], [[13, 14, 17]]⟩,
  ⟨[(0, 8)], 2, [16, 19], [[16, 17, 20], [19, 20, 38]]⟩,
  ⟨[(2, 9)], 1, [24, 25], [[24, 25, 33]]⟩,
  ⟨[(6, 9)], 2, [23, 26], [[23, 25, 27], [26, 27, 29]]⟩,
  ⟨[(2, 9), (6, 10)], 2, [18, 21], [[21, 22, 24], [18, 19, 22]]⟩,
  ⟨[(0, 3), (1, 5), (2, 4), (3, 7), (4, 7), (5, 8), (6, 9), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[600337, 35989777, 1151674641, 34360338705, 33, 137439553809, 18705, 529, 65, 4, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [], [], [], [], [], [25], [], [], [14], [], [10], [], [], [8, 10], [], [7], [], [], [5, 7], [], [1], [], [0, 1], [], [], [2], [], [2, 3], [], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31], [0, 1, 4], [0, 1, 2, 3, 4, 11, 12], [], [5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 26, 27, 31], [], [5, 6, 7], [2, 3, 11], [0, 1, 2, 3, 4, 11, 12, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31], [5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 26, 27, 30, 31], [5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 25, 26, 27, 28, 29, 30, 31], [5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 23, 24, 25, 26, 27, 28, 29, 30, 31], [5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 26, 27], [26], [25, 28], [5, 6, 7, 18], [5, 6, 7, 8, 9, 10, 16, 18], [5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18], [8, 9, 10], [14, 15], [23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7414


open D7414
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D7414
noncomputable def D2373seed1_0 := weave 18 Bench.D2373.init Bench.D5218.init
noncomputable def D2373seed1_1 := weave 18 Bench.D5671.init Bench.D7414.init
noncomputable def D2373seed2_0 := weave 19 D2373seed1_0 D2373seed1_1
theorem D2373v0 : Verified Wide12x2.dims Wide12x2.wires D2373seed2_0 0 D2373seed2_0 := start _ _ _
theorem D2373ck5 : checkChunk Wide12x2.dims Wide12x2.wires (validMask Wide12x2.dims) 5 D2373seed2_0 = true := by decide +kernel
theorem D2373v5 : Verified Wide12x2.dims Wide12x2.wires D2373seed2_0 5 (validMask Wide12x2.dims) := chunk_verified (n:=5) Wide12x2.good Wide12x2.perm D2373v0 D2373ck5
theorem D2373split2_0 : Full Wide12x1.dims Wide12x1.wires D2373seed1_0 5 ∧ Full Wide12x1.dims Wide12x1.wires D2373seed1_1 5 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2373v5
theorem D2373split1_0 : Full gs net Bench.D2373.init 5 ∧ Full gs net Bench.D5218.init 5 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2373split2_0.1
theorem D2373split1_1 : Full gs net Bench.D5671.init 5 ∧ Full gs net Bench.D7414.init 5 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2373split2_0.2
theorem Bench.D2373.result : Certified Bench.D2373.D2373.patch 5 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2373.program_ok routing D2373split1_0.1
#print axioms Bench.D2373.result
theorem Bench.D5218.result : Certified Bench.D5218.D5218.patch 5 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5218.program_ok routing D2373split1_0.2
#print axioms Bench.D5218.result
theorem Bench.D5671.result : Certified Bench.D5671.D5671.patch 5 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5671.program_ok routing D2373split1_1.1
#print axioms Bench.D5671.result
theorem Bench.D7414.result : Certified Bench.D7414.D7414.patch 5 :=
  DFlat.Cache.certify LocalDB.valid Bench.D7414.program_ok routing D2373split1_1.2
#print axioms Bench.D7414.result
