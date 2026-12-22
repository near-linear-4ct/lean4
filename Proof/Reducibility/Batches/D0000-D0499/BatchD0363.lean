import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0363
namespace D0363
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 16), (1, 2), (1, 13), (1, 16), (2, 3), (2, 13), (3, 4), (3, 13), (3, 14), (4, 5), (4, 14), (4, 15), (5, 6), (5, 15), (6, 7), (6, 12), (6, 15), (7, 8), (7, 12), (7, 17), (8, 9), (8, 17), (8, 18), (9, 10), (9, 18), (9, 19), (10, 11), (10, 19), (11, 16), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 16), (14, 15), (16, 17), (16, 20), (17, 18), (17, 20), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [30, 32, 42], [[30, 32, 42]]⟩,
  ⟨[(1, 2)], 1, [31, 47], [[31, 32, 47]]⟩,
  ⟨[(1, 3)], 1, [41, 44], [[41, 42, 44]]⟩,
  ⟨[(1, 3)], 2, [43, 45], [[45, 46, 47], [43, 44, 46]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 45]]⟩,
  ⟨[(3, 5)], 2, [22, 23], [[23, 24, 43], [22, 24, 26]]⟩,
  ⟨[(2, 4), (3, 5)], 2, [25, 28], [[28, 29, 31], [25, 27, 29]]⟩,
  ⟨[(3, 5)], 1, [19, 21], [[19, 21, 23]]⟩,
  ⟨[(1, 5)], 2, [20, 36], [[20, 21, 37], [36, 37, 41]]⟩,
  ⟨[(0, 6)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 6)], 2, [4, 33], [[4, 5, 39], [33, 36, 39]]⟩,
  ⟨[], 1, [34, 38], [[33, 34, 38]]⟩,
  ⟨[(7, 8)], 1, [35, 40], [[34, 35, 40]]⟩,
  ⟨[(5, 9)], 2, [16, 18], [[17, 18, 35], [16, 17, 20]]⟩,
  ⟨[(5, 9)], 1, [12, 13], [[12, 13, 40]]⟩,
  ⟨[(5, 9)], 2, [11, 14], [[11, 13, 15], [14, 15, 18]]⟩,
  ⟨[(7, 10)], 1, [9, 10], [[9, 10, 38]]⟩,
  ⟨[(6, 11)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(5, 10), (6, 11)], 2, [8], [[8, 10, 12]]⟩,
  ⟨[(1, 5), (2, 6), (3, 10), (4, 9), (5, 7), (6, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[149833, 17, 1097, 8521, 4, 2181449, 17385801, 139020617, 4601760073],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [13], [], [2], [], [1, 2], [], [], [0], [], [], [4], [], [], [4, 5], [], [8], [], [], [17], [], [], [21], [], [], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [18, 19], [], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10], [0, 4, 5, 6, 7, 9], [4, 5, 7], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13], [8, 15], [1, 2, 3], [11, 13], [0, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [17, 20], [17, 18, 19, 20, 21, 22, 23, 24, 26], [21, 22], [18, 19, 21, 22, 23, 26], [18, 19, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0363


open D0363
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0363
namespace Bench.D0365
namespace D0365
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 14), (1, 17), (2, 3), (2, 14), (3, 4), (3, 12), (3, 14), (4, 5), (4, 12), (5, 6), (5, 12), (5, 13), (6, 7), (6, 13), (6, 15), (7, 8), (7, 15), (7, 16), (8, 9), (8, 16), (8, 18), (9, 10), (9, 18), (9, 20), (10, 11), (10, 20), (11, 17), (11, 19), (11, 20), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 17), (15, 16), (15, 17), (16, 17), (16, 18), (16, 19), (17, 19), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [16, 18, 20], [[16, 18, 20]]⟩,
  ⟨[], 1, [21, 39], [[20, 21, 39]]⟩,
  ⟨[(1, 3)], 1, [17, 36], [[17, 18, 36]]⟩,
  ⟨[], 1, [35, 37], [[35, 36, 37]]⟩,
  ⟨[(1, 4)], 2, [38, 41], [[39, 40, 41], [37, 38, 40]]⟩,
  ⟨[(4, 5)], 1, [4, 5], [[4, 5, 38]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [30], [[1, 2, 30]]⟩,
  ⟨[(4, 6)], 2, [31, 43], [[41, 43, 44], [30, 31, 44]]⟩,
  ⟨[(2, 7)], 1, [19, 23], [[19, 21, 23]]⟩,
  ⟨[(2, 7)], 2, [24, 45], [[23, 24, 42], [42, 43, 45]]⟩,
  ⟨[(6, 7)], 2, [32, 46], [[45, 46, 47], [31, 32, 47]]⟩,
  ⟨[(6, 7)], 2, [22, 27], [[22, 24, 26], [26, 27, 46]]⟩,
  ⟨[(6, 7)], 2, [25, 28], [[28, 29, 32], [25, 27, 29]]⟩,
  ⟨[(1, 8)], 1, [33, 34], [[33, 34, 35]]⟩,
  ⟨[(3, 9)], 2, [13, 14], [[14, 15, 33], [13, 15, 17]]⟩,
  ⟨[(3, 9)], 1, [9, 10], [[9, 10, 34]]⟩,
  ⟨[(5, 9)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [8, 11], [[11, 12, 14], [8, 9, 12]]⟩,
  ⟨[(0, 4), (1, 3), (2, 5), (3, 9), (4, 10), (5, 8), (6, 10), (7, 8), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 35145, 17, 272713, 2173257, 4, 17377609, 2454268233, 139012425],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [20], [], [3], [], [], [2, 3], [], [1], [], [0, 1], [], [], [6], [], [], [27], [], [], [16], [], [], [10], [], [], [9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27], [], [8, 9], [0, 1, 5], [2, 3, 4], [0, 1, 2, 3, 4, 5, 7], [6, 25], [0, 1, 2, 3, 4, 5, 6, 7, 24, 25], [20, 21], [26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 20, 21, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 20, 21, 22, 23, 24, 25, 26, 27], [14, 16], [8, 9, 10, 11, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27], [8, 9, 10, 11, 12, 13], [10, 11], [8, 9, 13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0365


open D0365
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0365
namespace Bench.D0421
namespace D0421
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 16), (1, 19), (2, 3), (2, 12), (2, 16), (3, 4), (3, 12), (4, 5), (4, 12), (4, 13), (5, 6), (5, 13), (6, 7), (6, 13), (6, 17), (7, 8), (7, 17), (8, 9), (8, 15), (8, 17), (9, 10), (9, 15), (10, 11), (10, 15), (10, 18), (11, 18), (11, 19), (12, 13), (12, 14), (12, 16), (13, 14), (13, 17), (14, 16), (14, 17), (14, 18), (15, 17), (15, 18), (16, 18), (16, 19), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 30], [[1, 2, 30]]⟩,
  ⟨[], 1, [29, 44], [[29, 30, 44]]⟩,
  ⟨[(0, 2)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 2, [4, 41], [[4, 5, 42], [41, 42, 44]]⟩,
  ⟨[], 1, [36, 38], [[36, 38, 41]]⟩,
  ⟨[(3, 4)], 1, [32, 33], [[32, 33, 36]]⟩,
  ⟨[(2, 4)], 2, [3, 7], [[7, 8, 33], [3, 4, 8]]⟩,
  ⟨[(3, 5)], 1, [37, 43], [[37, 38, 43]]⟩,
  ⟨[(2, 6)], 2, [31, 35], [[34, 35, 37], [31, 32, 34]]⟩,
  ⟨[(1, 6)], 1, [26, 28], [[26, 28, 29]]⟩,
  ⟨[(2, 6)], 2, [27, 39], [[27, 28, 40], [39, 40, 43]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 39]]⟩,
  ⟨[(6, 8)], 2, [21, 24], [[21, 22, 25], [24, 25, 27]]⟩,
  ⟨[(5, 8)], 1, [12, 13], [[12, 13, 31]]⟩,
  ⟨[(3, 9)], 2, [6, 9], [[6, 7, 10], [9, 10, 12]]⟩,
  ⟨[(1, 9)], 1, [17, 18], [[17, 18, 35]]⟩,
  ⟨[(3, 10)], 2, [11, 14], [[14, 15, 17], [11, 13, 15]]⟩,
  ⟨[(3, 9), (6, 10)], 2, [16, 19], [[19, 20, 23], [16, 18, 20]]⟩,
  ⟨[(1, 4), (2, 8), (3, 4), (5, 6), (6, 9), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 8777, 4294967433, 4803145, 17, 281161, 287918665, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [23], [], [], [18], [], [5], [], [5, 6], [], [], [3], [], [2, 3], [], [], [1], [], [], [0, 1], [], [8], [], [8, 9], [], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [5, 6, 7], [], [17, 18], [5, 6, 7, 15], [2, 3, 4], [17, 18, 19], [2, 3, 4, 5, 6, 7, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16], [0, 1, 10], [8, 9, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20], [21, 23], [0, 1, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0421


open D0421
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0421
namespace Bench.D0801
namespace D0801
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 15), (1, 19), (2, 3), (2, 13), (2, 15), (2, 17), (3, 4), (3, 13), (4, 5), (4, 13), (4, 14), (5, 6), (5, 14), (6, 7), (6, 12), (6, 14), (7, 8), (7, 12), (7, 18), (8, 9), (8, 18), (9, 10), (9, 16), (9, 18), (10, 11), (10, 16), (11, 16), (11, 19), (12, 13), (12, 14), (12, 18), (13, 14), (13, 17), (13, 18), (15, 16), (15, 17), (15, 19), (16, 17), (16, 18), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [8, 9, 39], [[8, 9, 39]]⟩,
  ⟨[], 1, [38, 41], [[38, 39, 41]]⟩,
  ⟨[(1, 3)], 1, [7, 36], [[7, 9, 36]]⟩,
  ⟨[(1, 3)], 2, [37, 42], [[36, 37, 44], [41, 42, 44]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 42]]⟩,
  ⟨[(4, 5)], 1, [25, 29], [[25, 26, 29]]⟩,
  ⟨[], 1, [28, 30], [[28, 29, 30]]⟩,
  ⟨[(2, 6)], 2, [31, 40], [[38, 40, 43], [30, 31, 43]]⟩,
  ⟨[(6, 7)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[], 2, [0, 4], [[4, 5, 40], [0, 2, 5]]⟩,
  ⟨[(0, 6)], 2, [3], [[3, 4, 8]]⟩,
  ⟨[(3, 6)], 1, [32, 34], [[32, 34, 37]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 34]]⟩,
  ⟨[(4, 7)], 2, [20, 23], [[20, 22, 24], [23, 24, 27]]⟩,
  ⟨[(4, 8)], 1, [17, 18], [[17, 18, 21]]⟩,
  ⟨[(6, 8)], 2, [19, 35], [[18, 19, 33], [32, 33, 35]]⟩,
  ⟨[], 1, [13, 14], [[13, 14, 35]]⟩,
  ⟨[(8, 9)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(1, 9), (8, 10)], 2, [6, 10], [[6, 7, 11], [10, 11, 13]]⟩,
  ⟨[(1, 3), (2, 9), (3, 10), (4, 10), (5, 8), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[300105, 137, 17481, 17, 76715081, 521, 4363337, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [14], [], [], [12], [], [], [0], [], [0, 1], [], [], [2], [], [], [2, 3], [], [7], [], [], [8], [], [], [8, 9], [], [19], [18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6], [2, 3, 5], [7, 10], [0, 1, 4], [23], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 20, 21, 22, 23, 24, 25], [12, 25], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 20, 21, 22, 23], [8, 9, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 21, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0801


open D0801
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0801
namespace Bench.D1611
namespace D1611
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 18), (1, 19), (2, 3), (2, 19), (3, 4), (3, 13), (3, 19), (4, 5), (4, 12), (4, 13), (4, 17), (5, 6), (5, 17), (6, 7), (6, 14), (6, 15), (6, 17), (7, 8), (7, 14), (8, 9), (8, 14), (8, 16), (9, 10), (9, 16), (9, 20), (10, 11), (10, 20), (11, 12), (11, 18), (11, 20), (12, 13), (12, 15), (12, 16), (12, 17), (12, 18), (12, 20), (13, 18), (13, 19), (14, 15), (14, 16), (15, 16), (15, 17), (16, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [9, 10, 41], [[9, 10, 41]]⟩,
  ⟨[], 1, [40, 47], [[40, 41, 47]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 47]]⟩,
  ⟨[(1, 3)], 2, [3, 6], [[6, 7, 10], [3, 5, 7]]⟩,
  ⟨[(0, 4)], 1, [8, 13], [[8, 9, 13]]⟩,
  ⟨[(2, 4)], 2, [12, 38], [[34, 38, 40], [12, 13, 34]]⟩,
  ⟨[(1, 5)], 1, [0, 2], [[0, 2, 4]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(1, 5)], 2, [31], [[31, 32, 38]]⟩,
  ⟨[(4, 5)], 1, [14, 37], [[12, 14, 37]]⟩,
  ⟨[(5, 6)], 1, [11, 16], [[11, 14, 16]]⟩,
  ⟨[], 1, [15, 20], [[15, 16, 20]]⟩,
  ⟨[(5, 7)], 2, [19, 35], [[35, 37, 45], [19, 20, 45]]⟩,
  ⟨[], 1, [36, 44], [[35, 36, 44]]⟩,
  ⟨[(7, 8)], 2, [18, 43], [[42, 43, 44], [18, 19, 42]]⟩,
  ⟨[(4, 8), (7, 9)], 2, [33, 46], [[36, 39, 46], [31, 33, 39]]⟩,
  ⟨[(4, 9)], 1, [17, 22], [[17, 18, 22]]⟩,
  ⟨[(7, 9)], 2, [21, 25], [[24, 25, 43], [21, 22, 24]]⟩,
  ⟨[(4, 9)], 2, [23, 28], [[27, 28, 46], [23, 25, 27]]⟩,
  ⟨[(8, 9)], 2, [26, 29], [[26, 28, 30], [29, 30, 33]]⟩,
  ⟨[(0, 1), (1, 3), (2, 3), (4, 6), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4425, 585, 297289, 559433, 35817801, 16713, 4, 33, 279087433],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [19], [], [], [24], [], [], [23, 24], [], [], [22], [], [], [15], [], [], [], [14, 15], [], [6], [], [5, 6], [], [], [3], [], [], [0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1], [21, 22], [12, 13, 14, 15, 16], [4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16], [16], [19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16], [19, 23, 24, 25, 26, 27], [23, 24, 27], [10], [4, 5, 6], [4, 5, 6, 9, 10], [13, 14, 15], [2, 3], [19, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1611


open D1611
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1611
namespace Bench.D1612
namespace D1612
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 18), (3, 4), (3, 15), (3, 16), (3, 18), (4, 5), (4, 16), (5, 6), (5, 13), (5, 16), (6, 7), (6, 13), (7, 8), (7, 12), (7, 13), (7, 17), (8, 9), (8, 14), (8, 17), (9, 10), (9, 14), (10, 11), (10, 14), (10, 15), (10, 19), (11, 19), (11, 20), (12, 13), (12, 15), (12, 16), (12, 17), (13, 16), (14, 15), (14, 17), (15, 16), (15, 17), (15, 18), (15, 19), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [6, 7, 11], [[6, 7, 11]]⟩,
  ⟨[], 1, [9, 43], [[9, 11, 43]]⟩,
  ⟨[(1, 3)], 1, [3, 4], [[3, 4, 7]]⟩,
  ⟨[(1, 4)], 1, [44, 45], [[43, 44, 45]]⟩,
  ⟨[(1, 4)], 2, [5, 47], [[4, 5, 46], [45, 46, 47]]⟩,
  ⟨[(2, 5)], 1, [10, 41], [[9, 10, 41]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 41]]⟩,
  ⟨[(6, 7)], 1, [37, 42], [[35, 37, 42]]⟩,
  ⟨[], 1, [39, 40], [[39, 40, 42]]⟩,
  ⟨[(1, 9)], 2, [29, 31], [[29, 30, 39], [30, 31, 44]]⟩,
  ⟨[(2, 9)], 1, [32, 33], [[32, 33, 47]]⟩,
  ⟨[], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(4, 9)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 8), (4, 9)], 2, [28], [[28, 31, 32]]⟩,
  ⟨[(6, 8)], 1, [34, 38], [[34, 36, 38]]⟩,
  ⟨[(7, 9)], 2, [21, 22], [[20, 21, 34], [20, 22, 37]]⟩,
  ⟨[(1, 8)], 2, [19, 24], [[19, 22, 25], [24, 25, 40]]⟩,
  ⟨[(7, 9)], 1, [15, 16], [[15, 16, 38]]⟩,
  ⟨[(1, 10)], 2, [14, 17], [[17, 18, 21], [14, 15, 18]]⟩,
  ⟨[(1, 9), (5, 10)], 2, [8, 12], [[8, 10, 13], [12, 13, 16]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [23, 26], [[23, 24, 27], [26, 27, 29]]⟩,
  ⟨[(0, 4), (1, 3), (2, 4), (3, 4), (4, 7), (5, 7), (6, 7), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1200457, 37193, 17453385, 585, 1097, 4346185, 17, 2223657289, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [13], [], [25], [], [], [], [25, 27], [], [2], [], [], [2, 3], [], [5], [], [], [4, 5], [], [], [], [7], [], [0], [], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 18, 19, 20, 21], [], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [4, 5, 9], [2, 3, 4, 5, 6, 9, 11, 20, 21], [2, 3, 4, 5, 6, 9, 11], [10], [2, 3, 6], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19, 20, 21], [7, 8], [21], [2, 3, 4, 5, 6, 9, 10, 11, 19, 20, 21], [25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27], [13, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1612


open D1612
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1612
namespace Bench.D1614
namespace D1614
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 14), (1, 19), (1, 20), (2, 3), (2, 19), (3, 4), (3, 12), (3, 19), (4, 5), (4, 12), (5, 6), (5, 12), (5, 17), (6, 7), (6, 17), (7, 8), (7, 13), (7, 14), (7, 16), (7, 17), (8, 9), (8, 13), (9, 10), (9, 13), (9, 15), (10, 11), (10, 15), (10, 18), (11, 18), (11, 20), (12, 16), (12, 17), (12, 19), (13, 14), (13, 15), (14, 15), (14, 16), (14, 18), (14, 19), (14, 20), (15, 18), (16, 17), (16, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 33], [[1, 2, 33]]⟩,
  ⟨[(0, 1)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[], 1, [4, 43], [[4, 6, 43]]⟩,
  ⟨[(0, 2)], 2, [32, 41], [[41, 43, 47], [32, 33, 47]]⟩,
  ⟨[(2, 3)], 1, [29, 31], [[29, 31, 32]]⟩,
  ⟨[(2, 3)], 2, [30, 39], [[39, 41, 44], [30, 31, 44]]⟩,
  ⟨[(0, 4)], 1, [5, 42], [[4, 5, 42]]⟩,
  ⟨[], 1, [40, 46], [[40, 42, 46]]⟩,
  ⟨[(5, 6)], 1, [21, 22], [[21, 22, 40]]⟩,
  ⟨[], 1, [23, 45], [[22, 23, 45]]⟩,
  ⟨[(5, 7)], 2, [35, 36], [[34, 35, 45], [34, 36, 46]]⟩,
  ⟨[(0, 7), (6, 8)], 2, [20, 38], [[20, 21, 37], [37, 38, 39]]⟩,
  ⟨[(3, 7)], 2, [26, 27], [[26, 28, 30], [27, 28, 38]]⟩,
  ⟨[(0, 8)], 1, [15, 16], [[15, 16, 35]]⟩,
  ⟨[(5, 8)], 2, [14, 17], [[17, 18, 23], [14, 16, 18]]⟩,
  ⟨[(0, 8), (3, 9)], 2, [19, 24], [[24, 25, 27], [19, 20, 25]]⟩,
  ⟨[(6, 9)], 1, [10, 11], [[10, 11, 36]]⟩,
  ⟨[(5, 10)], 2, [9, 12], [[9, 10, 13], [12, 13, 15]]⟩,
  ⟨[(4, 9), (5, 10)], 2, [3, 7], [[3, 5, 8], [7, 8, 11]]⟩,
  ⟨[(0, 1), (1, 9), (2, 10), (3, 4), (4, 5), (5, 9), (6, 9), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1161, 1200777, 17, 285889161, 4346505, 70281, 2232046217, 33, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [26], [], [0], [], [], [0, 1], [], [2], [], [2, 3], [], [], [8], [], [], [0, 1, 2, 3, 4, 7, 8, 9, 14, 15, 16, 17, 18, 19], [], [7, 8], [], [6], [], [5, 6], [], [], [10], [], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [2, 3, 7, 8, 9, 14, 16], [2, 3, 9], [0, 1, 4], [0, 1, 2, 3, 4, 7, 8, 9, 12, 14, 15, 16, 17, 18, 19], [5, 6, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 7, 8, 9, 14, 15, 16, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [19], [25, 26], [10, 21], [7, 8, 16], [0, 1, 2, 3, 4, 7, 8, 9, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1614


open D1614
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1614
namespace Bench.D1619
namespace D1619
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 18), (2, 19), (3, 4), (3, 16), (3, 18), (4, 5), (4, 16), (5, 6), (5, 16), (5, 17), (6, 7), (6, 12), (6, 14), (6, 17), (7, 8), (7, 14), (8, 9), (8, 14), (8, 15), (9, 10), (9, 15), (10, 11), (10, 13), (10, 15), (11, 12), (11, 13), (11, 20), (12, 13), (12, 14), (12, 17), (12, 18), (12, 19), (12, 20), (13, 14), (13, 15), (14, 15), (16, 17), (16, 18), (17, 18), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 37, 45], [[36, 37, 45]]⟩,
  ⟨[(1, 2)], 1, [38, 46], [[37, 38, 46]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 46]]⟩,
  ⟨[(1, 4)], 1, [43, 44], [[43, 44, 45]]⟩,
  ⟨[(3, 4)], 2, [6, 10], [[10, 11, 44], [6, 7, 11]]⟩,
  ⟨[(2, 5)], 1, [39, 47], [[38, 39, 47]]⟩,
  ⟨[(1, 5)], 2, [3, 5], [[4, 5, 47], [3, 4, 8]]⟩,
  ⟨[(1, 6)], 1, [31, 33], [[31, 33, 39]]⟩,
  ⟨[], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(1, 6)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 6)], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[(3, 6)], 2, [12, 16], [[12, 13, 15], [15, 16, 43]]⟩,
  ⟨[(0, 6)], 2, [14, 18], [[18, 20, 36], [14, 16, 20]]⟩,
  ⟨[(1, 7)], 1, [32, 34], [[31, 32, 34]]⟩,
  ⟨[(7, 8)], 1, [28, 29], [[28, 29, 32]]⟩,
  ⟨[(7, 9)], 1, [35, 40], [[34, 35, 40]]⟩,
  ⟨[(7, 9)], 2, [30, 42], [[29, 30, 41], [40, 41, 42]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [19], [[18, 19, 35]]⟩,
  ⟨[(7, 9)], 1, [24, 25], [[24, 25, 42]]⟩,
  ⟨[(1, 9)], 2, [23, 26], [[23, 25, 27], [26, 27, 30]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [17, 21], [[17, 19, 22], [21, 22, 24]]⟩,
  ⟨[(0, 2), (1, 5), (2, 4), (5, 6), (6, 9), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[283209, 614617673, 545353, 35803721, 1097, 70217, 137, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [16], [], [], [20], [], [], [23], [], [15], [], [13, 15], [], [], [], [], [12], [], [0], [], [0, 1], [], [], [2], [], [], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8], [5], [11, 12], [11, 12, 13, 14, 15, 22, 23, 24, 27], [11, 12, 13, 14, 15, 20, 22, 23, 24, 25, 26, 27], [11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 6, 7], [2, 3, 6], [0, 1, 4], [13, 14, 15], [22, 23], [13, 14, 15, 22, 23, 24], [20, 25], [16, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1619


open D1619
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1619
noncomputable def D0363seed1_0 := weave 18 Bench.D0363.init Bench.D0365.init
noncomputable def D0363seed1_1 := weave 18 Bench.D0421.init Bench.D0801.init
noncomputable def D0363seed1_2 := weave 18 Bench.D1611.init Bench.D1612.init
noncomputable def D0363seed1_3 := weave 18 Bench.D1614.init Bench.D1619.init
noncomputable def D0363seed2_0 := weave 19 D0363seed1_0 D0363seed1_1
noncomputable def D0363seed2_1 := weave 19 D0363seed1_2 D0363seed1_3
noncomputable def D0363seed3_0 := weave 20 D0363seed2_0 D0363seed2_1
theorem D0363v0 : Verified Wide12x3.dims Wide12x3.wires D0363seed3_0 0 D0363seed3_0 := start _ _ _
theorem D0363ck10 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 10 D0363seed3_0 = true := by decide +kernel
theorem D0363v10 : Verified Wide12x3.dims Wide12x3.wires D0363seed3_0 10 (validMask Wide12x3.dims) := chunk_verified (n:=10) Wide12x3.good Wide12x3.perm D0363v0 D0363ck10
theorem D0363split3_0 : Full Wide12x2.dims Wide12x2.wires D0363seed2_0 10 ∧ Full Wide12x2.dims Wide12x2.wires D0363seed2_1 10 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0363v10
theorem D0363split2_0 : Full Wide12x1.dims Wide12x1.wires D0363seed1_0 10 ∧ Full Wide12x1.dims Wide12x1.wires D0363seed1_1 10 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0363split3_0.1
theorem D0363split2_1 : Full Wide12x1.dims Wide12x1.wires D0363seed1_2 10 ∧ Full Wide12x1.dims Wide12x1.wires D0363seed1_3 10 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0363split3_0.2
theorem D0363split1_0 : Full gs net Bench.D0363.init 10 ∧ Full gs net Bench.D0365.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0363split2_0.1
theorem D0363split1_1 : Full gs net Bench.D0421.init 10 ∧ Full gs net Bench.D0801.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0363split2_0.2
theorem D0363split1_2 : Full gs net Bench.D1611.init 10 ∧ Full gs net Bench.D1612.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0363split2_1.1
theorem D0363split1_3 : Full gs net Bench.D1614.init 10 ∧ Full gs net Bench.D1619.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0363split2_1.2
theorem Bench.D0363.result : Certified Bench.D0363.D0363.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0363.program_ok routing D0363split1_0.1
#print axioms Bench.D0363.result
theorem Bench.D0365.result : Certified Bench.D0365.D0365.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0365.program_ok routing D0363split1_0.2
#print axioms Bench.D0365.result
theorem Bench.D0421.result : Certified Bench.D0421.D0421.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0421.program_ok routing D0363split1_1.1
#print axioms Bench.D0421.result
theorem Bench.D0801.result : Certified Bench.D0801.D0801.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0801.program_ok routing D0363split1_1.2
#print axioms Bench.D0801.result
theorem Bench.D1611.result : Certified Bench.D1611.D1611.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1611.program_ok routing D0363split1_2.1
#print axioms Bench.D1611.result
theorem Bench.D1612.result : Certified Bench.D1612.D1612.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1612.program_ok routing D0363split1_2.2
#print axioms Bench.D1612.result
theorem Bench.D1614.result : Certified Bench.D1614.D1614.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1614.program_ok routing D0363split1_3.1
#print axioms Bench.D1614.result
theorem Bench.D1619.result : Certified Bench.D1619.D1619.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1619.program_ok routing D0363split1_3.2
#print axioms Bench.D1619.result
