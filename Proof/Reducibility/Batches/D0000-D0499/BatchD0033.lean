import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0033
namespace D0033
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 16), (2, 17), (3, 4), (3, 16), (4, 5), (4, 15), (4, 16), (5, 6), (5, 15), (6, 7), (6, 15), (6, 18), (7, 8), (7, 12), (7, 13), (7, 18), (8, 9), (8, 12), (9, 10), (9, 12), (9, 14), (10, 11), (10, 14), (11, 14), (11, 19), (12, 13), (12, 14), (13, 14), (13, 17), (13, 18), (13, 19), (14, 19), (15, 16), (15, 18), (16, 17), (16, 18), (17, 18), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [20, 21, 32], [[20, 21, 32]]⟩,
  ⟨[(0, 2)], 1, [19, 24], [[19, 20, 24]]⟩,
  ⟨[], 1, [23, 26], [[23, 24, 26]]⟩,
  ⟨[(0, 3)], 2, [27, 34], [[26, 27, 33], [32, 33, 34]]⟩,
  ⟨[(1, 4)], 1, [22, 36], [[21, 22, 36]]⟩,
  ⟨[], 1, [35, 43], [[35, 36, 43]]⟩,
  ⟨[(1, 6)], 2, [38, 44], [[34, 37, 38], [35, 37, 44]]⟩,
  ⟨[(3, 6)], 1, [25, 29], [[25, 27, 29]]⟩,
  ⟨[(5, 6)], 2, [28, 31], [[30, 31, 38], [28, 29, 30]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(3, 6)], 2, [0, 4], [[0, 2, 5], [4, 5, 44]]⟩,
  ⟨[], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(1, 7)], 2, [7, 42], [[7, 8, 41], [41, 42, 43]]⟩,
  ⟨[(4, 8)], 1, [16, 18], [[16, 18, 22]]⟩,
  ⟨[(4, 8)], 2, [17, 39], [[17, 18, 40], [39, 40, 42]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 39]]⟩,
  ⟨[(7, 9)], 2, [6, 9], [[6, 7, 10], [9, 10, 13]]⟩,
  ⟨[(7, 9), (8, 10)], 2, [11, 14], [[11, 12, 15], [14, 15, 17]]⟩,
  ⟨[(0, 6), (2, 7), (3, 8), (4, 9), (5, 10), (6, 9), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1133129, 2181705, 143215177, 4681, 137, 17, 281161, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [11], [], [], [10], [], [2], [], [], [2, 3], [], [0], [], [0, 1], [], [], [], [], [7], [], [24], [], [23, 24], [], [], [16], [15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [25], [21, 23, 24], [21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19, 20], [7, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18, 19, 20, 21, 22, 23, 24, 25], [2, 3, 4], [0, 1, 5], [8, 10], [0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10], [11, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0033


open D0033
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0033
namespace Bench.D0135
namespace D0135
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 12), (1, 20), (2, 3), (2, 12), (2, 17), (2, 19), (3, 4), (3, 13), (3, 17), (4, 5), (4, 13), (4, 15), (5, 6), (5, 15), (6, 7), (6, 15), (6, 18), (7, 8), (7, 18), (8, 9), (8, 16), (8, 18), (9, 10), (9, 14), (9, 16), (9, 19), (10, 11), (10, 14), (11, 14), (11, 20), (12, 14), (12, 19), (12, 20), (13, 15), (13, 16), (13, 17), (14, 19), (14, 20), (15, 16), (15, 18), (16, 17), (16, 18), (16, 19), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 4, 7], [[3, 4, 7]]⟩,
  ⟨[], 1, [9, 35], [[7, 9, 35]]⟩,
  ⟨[], 1, [34, 40], [[34, 35, 40]]⟩,
  ⟨[(1, 4)], 2, [5, 41], [[34, 36, 41], [4, 5, 36]]⟩,
  ⟨[(1, 4)], 1, [27, 29], [[27, 29, 40]]⟩,
  ⟨[(2, 5)], 1, [8, 47], [[8, 9, 47]]⟩,
  ⟨[(2, 5)], 2, [28, 44], [[44, 46, 47], [28, 29, 46]]⟩,
  ⟨[(2, 6)], 1, [6, 12], [[6, 8, 12]]⟩,
  ⟨[(2, 6)], 2, [11, 38], [[38, 39, 44], [11, 12, 39]]⟩,
  ⟨[(3, 7)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [33], [[1, 2, 33]]⟩,
  ⟨[(1, 7)], 2, [32], [[32, 33, 41]]⟩,
  ⟨[(3, 7)], 1, [37, 42], [[37, 38, 42]]⟩,
  ⟨[(6, 8)], 2, [10, 15], [[14, 15, 37], [10, 11, 14]]⟩,
  ⟨[(3, 7), (4, 8)], 2, [26, 30], [[30, 31, 32], [26, 27, 31]]⟩,
  ⟨[(5, 8)], 1, [23, 24], [[23, 24, 28]]⟩,
  ⟨[(6, 8)], 2, [25, 43], [[42, 43, 45], [24, 25, 45]]⟩,
  ⟨[(8, 9)], 1, [21, 22], [[21, 22, 25]]⟩,
  ⟨[(8, 9)], 2, [18, 19], [[18, 20, 22], [19, 20, 43]]⟩,
  ⟨[(4, 9)], 2, [13, 16], [[16, 17, 19], [13, 15, 17]]⟩,
  ⟨[(0, 1), (4, 9), (5, 10), (6, 9), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 2121, 145040457, 33865, 19211337, 265, 1123401, 521, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [15], [], [27], [], [], [], [], [18], [], [11], [], [], [1], [], [0, 1], [], [], [2], [], [], [2, 4], [], [], [7], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 16, 17, 18, 19, 20, 21], [], [9], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27], [26, 27], [15, 24], [10, 11], [0, 1, 2, 3, 4, 5, 6, 10, 11, 12], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6], [0, 1, 3], [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 16, 17, 18], [2, 4, 6], [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 16, 17, 18, 19, 21], [21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0135


open D0135
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0135
namespace Bench.D0136
namespace D0136
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 18), (3, 4), (3, 18), (3, 19), (4, 5), (4, 14), (4, 19), (5, 6), (5, 12), (5, 14), (5, 17), (6, 7), (6, 17), (7, 8), (7, 16), (7, 17), (8, 9), (8, 16), (9, 10), (9, 15), (9, 16), (10, 11), (10, 12), (10, 13), (10, 15), (11, 13), (11, 20), (12, 13), (12, 14), (12, 15), (12, 17), (13, 14), (13, 18), (13, 19), (13, 20), (14, 19), (15, 16), (15, 17), (16, 17), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 33], [[1, 2, 33]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 47], [[4, 5, 47]]⟩,
  ⟨[(0, 2)], 2, [32, 39], [[39, 41, 47], [32, 33, 41]]⟩,
  ⟨[], 1, [40, 46], [[39, 40, 46]]⟩,
  ⟨[(3, 4)], 1, [38, 42], [[38, 40, 42]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 42]]⟩,
  ⟨[(3, 5)], 2, [8, 9], [[8, 10, 13], [9, 10, 46]]⟩,
  ⟨[(3, 6)], 1, [11, 16], [[11, 12, 16]]⟩,
  ⟨[(4, 6)], 2, [15, 34], [[15, 16, 35], [34, 35, 38]]⟩,
  ⟨[(6, 7)], 1, [17, 37], [[15, 17, 37]]⟩,
  ⟨[], 1, [36, 44], [[36, 37, 44]]⟩,
  ⟨[(6, 9)], 2, [30, 31], [[29, 31, 36], [29, 30, 34]]⟩,
  ⟨[(2, 9)], 2, [28], [[28, 30, 32]]⟩,
  ⟨[(0, 7), (3, 8)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(2, 8)], 1, [25, 26], [[25, 26, 31]]⟩,
  ⟨[(6, 8)], 2, [27, 45], [[43, 44, 45], [26, 27, 43]]⟩,
  ⟨[(8, 9)], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[(8, 9)], 2, [20, 22], [[20, 21, 24], [21, 22, 45]]⟩,
  ⟨[(0, 9)], 2, [14, 18], [[14, 17, 19], [18, 19, 22]]⟩,
  ⟨[(0, 1), (1, 7), (3, 5), (5, 9), (6, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[35145, 1117014345, 4425, 76826953, 2378057, 133449, 17, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [26], [], [8], [], [8, 9], [], [], [], [18], [], [], [17], [], [], [0], [], [], [0, 1], [], [2], [], [], [2, 4], [], [0, 1, 2, 3, 4, 5, 6, 7, 11, 13, 14], [], [7], [10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14], [15, 17], [0, 1, 2, 3, 4, 5, 6, 13, 14], [14], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26], [18, 20], [2, 4, 6], [0, 1, 2, 3, 4, 5, 6], [0, 1, 3], [8, 9, 19], [25, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0136


open D0136
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0136
namespace Bench.D0139
namespace D0139
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 12), (1, 14), (1, 15), (1, 20), (2, 3), (2, 15), (3, 4), (3, 13), (3, 15), (4, 5), (4, 13), (5, 6), (5, 13), (5, 18), (6, 7), (6, 18), (6, 19), (7, 8), (7, 19), (8, 9), (8, 14), (8, 16), (8, 19), (9, 10), (9, 16), (10, 11), (10, 16), (10, 17), (11, 17), (11, 20), (12, 13), (12, 14), (12, 15), (12, 18), (12, 19), (13, 15), (13, 18), (14, 16), (14, 17), (14, 19), (14, 20), (16, 17), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [29, 31, 32], [[29, 31, 32]]⟩,
  ⟨[], 1, [33, 46], [[32, 33, 46]]⟩,
  ⟨[(1, 3)], 1, [30, 45], [[30, 31, 45]]⟩,
  ⟨[(1, 3)], 2, [41, 44], [[42, 44, 46], [41, 42, 45]]⟩,
  ⟨[(2, 4)], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(2, 3)], 2, [0, 5], [[0, 2, 7], [5, 7, 44]]⟩,
  ⟨[(2, 4)], 1, [24, 25], [[24, 25, 41]]⟩,
  ⟨[(4, 5)], 1, [26, 43], [[24, 26, 43]]⟩,
  ⟨[(2, 5)], 2, [4, 38], [[35, 38, 43], [4, 5, 35]]⟩,
  ⟨[(1, 5), (4, 6)], 2, [23, 27], [[27, 28, 30], [23, 25, 28]]⟩,
  ⟨[(4, 6)], 1, [37, 47], [[37, 38, 47]]⟩,
  ⟨[(6, 7)], 1, [34, 40], [[34, 37, 40]]⟩,
  ⟨[(1, 8)], 2, [6, 39], [[34, 36, 39], [4, 6, 36]]⟩,
  ⟨[(6, 8)], 1, [19, 20], [[19, 20, 47]]⟩,
  ⟨[(2, 8)], 2, [18, 21], [[21, 22, 26], [18, 20, 22]]⟩,
  ⟨[(1, 8), (2, 9)], 2, [15, 16], [[15, 17, 19], [16, 17, 40]]⟩,
  ⟨[(6, 9)], 1, [11, 12], [[11, 12, 39]]⟩,
  ⟨[(6, 10)], 2, [10, 13], [[13, 14, 16], [10, 11, 14]]⟩,
  ⟨[(6, 9), (7, 10)], 2, [3, 8], [[3, 6, 9], [8, 9, 12]]⟩,
  ⟨[(0, 3), (1, 9), (2, 10), (3, 6), (4, 7), (5, 8), (6, 9), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 2313, 33, 65, 35955977, 2292491529, 140553, 1090825, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [], [20], [], [0], [], [], [0, 1], [], [3], [], [2, 3], [], [], [5], [], [], [8], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18], [], [7, 8], [], [15], [], [14, 15], [], [27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27], [0, 1, 4, 10, 11], [17], [11], [0, 1, 2, 3, 4, 6, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13], [0, 1, 4], [2, 3, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 25], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 16, 17], [20, 21], [14, 15, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25], [5, 9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0139


open D0139
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0139
namespace Bench.D0140
namespace D0140
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 13), (1, 14), (1, 18), (1, 20), (2, 3), (2, 12), (2, 14), (3, 4), (3, 12), (4, 5), (4, 12), (4, 19), (5, 6), (5, 13), (5, 19), (5, 21), (6, 7), (6, 15), (6, 21), (7, 8), (7, 15), (8, 9), (8, 15), (8, 17), (9, 10), (9, 16), (9, 17), (10, 11), (10, 16), (11, 16), (11, 20), (12, 14), (12, 19), (13, 14), (13, 18), (13, 19), (13, 21), (14, 19), (15, 17), (15, 18), (15, 21), (16, 17), (16, 18), (16, 20), (17, 18), (18, 20), (18, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [17, 18, 39], [[17, 18, 39]]⟩,
  ⟨[], 1, [37, 41], [[37, 39, 41]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 41]]⟩,
  ⟨[(1, 3)], 2, [13, 14], [[13, 15, 18], [14, 15, 36]]⟩,
  ⟨[], 1, [11, 12], [[11, 12, 14]]⟩,
  ⟨[(1, 4)], 2, [8, 10], [[8, 9, 12], [9, 10, 35]]⟩,
  ⟨[(2, 4)], 2, [3, 4], [[4, 5, 37], [3, 5, 10]]⟩,
  ⟨[], 1, [6, 38], [[4, 6, 38]]⟩,
  ⟨[(0, 5)], 2, [19, 50], [[38, 40, 50], [17, 19, 40]]⟩,
  ⟨[(0, 6)], 1, [7, 49], [[6, 7, 49]]⟩,
  ⟨[(6, 7)], 1, [0, 2], [[0, 2, 7]]⟩,
  ⟨[], 1, [34], [[1, 2, 34]]⟩,
  ⟨[(6, 7)], 2, [33, 46], [[33, 34, 47], [46, 47, 49]]⟩,
  ⟨[], 1, [45, 48], [[45, 46, 48]]⟩,
  ⟨[(8, 9)], 1, [29, 30], [[29, 30, 45]]⟩,
  ⟨[(7, 10)], 2, [28, 31], [[28, 29, 32], [31, 32, 33]]⟩,
  ⟨[(0, 9), (8, 10)], 2, [42, 44], [[42, 43, 48], [43, 44, 50]]⟩,
  ⟨[(7, 10)], 2, [25, 26], [[25, 27, 30], [26, 27, 42]]⟩,
  ⟨[(5, 9), (7, 10)], 2, [16, 21], [[16, 19, 22], [21, 22, 44]]⟩,
  ⟨[(7, 9)], 2, [20, 23], [[20, 21, 24], [23, 24, 26]]⟩,
  ⟨[(0, 6), (1, 4), (3, 4), (5, 7), (6, 9), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[521, 17, 33, 2173193, 579938569, 143730953, 65, 35081, 4, 534793],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [], [15], [], [], [21], [], [22], [], [22, 24], [], [], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [25], [], [], [], [2], [], [0], [], [0, 1], [], [], [], [4], [], [8], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [21, 23], [22, 24, 26], [20], [19], [20, 21, 22, 23, 24, 26, 27, 28], [18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [21, 22, 23, 24, 26, 27], [0, 1, 5], [2, 3, 7, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3], [4, 10], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 5, 6, 7, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [15, 16], [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0140


open D0140
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0140
namespace Bench.D0163
namespace D0163
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 17), (3, 4), (3, 16), (3, 17), (4, 5), (4, 16), (5, 6), (5, 14), (5, 16), (6, 7), (6, 12), (6, 14), (7, 8), (7, 12), (8, 9), (8, 12), (8, 13), (9, 10), (9, 13), (9, 18), (10, 11), (10, 18), (11, 15), (11, 18), (11, 19), (12, 13), (12, 14), (13, 14), (13, 18), (14, 15), (14, 16), (14, 18), (15, 16), (15, 17), (15, 18), (15, 19), (16, 17), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [25, 26, 35], [[25, 26, 35]]⟩,
  ⟨[], 1, [34, 38], [[34, 35, 38]]⟩,
  ⟨[], 1, [36, 41], [[36, 38, 41]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 41]]⟩,
  ⟨[(1, 4)], 2, [24, 27], [[24, 26, 28], [27, 28, 30]]⟩,
  ⟨[(1, 5)], 1, [31, 42], [[29, 31, 42]]⟩,
  ⟨[(3, 6)], 1, [37, 39], [[36, 37, 39]]⟩,
  ⟨[(3, 6)], 2, [43, 44], [[39, 40, 43], [40, 42, 44]]⟩,
  ⟨[(2, 7)], 1, [32, 33], [[32, 33, 34]]⟩,
  ⟨[(0, 8)], 2, [21, 22], [[22, 23, 32], [21, 23, 25]]⟩,
  ⟨[(0, 8)], 1, [17, 18], [[17, 18, 33]]⟩,
  ⟨[(3, 8)], 2, [13, 15], [[13, 14, 18], [14, 15, 37]]⟩,
  ⟨[(0, 8), (3, 9)], 2, [16, 19], [[19, 20, 22], [16, 17, 20]]⟩,
  ⟨[(5, 9)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(2, 8)], 2, [0, 4], [[4, 5, 44], [0, 2, 5]]⟩,
  ⟨[(6, 9)], 1, [9, 10], [[9, 10, 43]]⟩,
  ⟨[(6, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(3, 9), (6, 10)], 2, [8, 11], [[8, 9, 12], [11, 12, 15]]⟩,
  ⟨[(0, 8), (1, 3), (2, 6), (3, 9), (4, 10), (5, 8), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[141641, 8989001, 18761, 690563401, 585, 17, 69806409, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [6], [], [2], [], [], [2, 3], [], [0], [], [], [0, 1], [], [], [10], [], [9], [], [8, 9], [], [], [14], [], [], [20], [], [20, 21], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [8, 9, 13], [10, 12], [8, 9, 10, 12, 13, 15], [14, 25], [8, 9, 10, 12, 13, 14, 15, 20, 21, 22, 23, 24, 25], [0, 1, 11], [8, 9, 10, 12, 13, 14, 15, 24, 25], [0, 1, 8, 9, 10, 11, 12, 13, 14, 15, 18, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25], [20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25], [2, 3, 4], [5, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0163


open D0163
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0163
namespace Bench.D0164
namespace D0164
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 17), (1, 18), (2, 3), (2, 18), (3, 4), (3, 15), (3, 18), (4, 5), (4, 15), (4, 19), (5, 6), (5, 19), (6, 7), (6, 12), (6, 19), (7, 8), (7, 12), (7, 13), (8, 9), (8, 13), (9, 10), (9, 13), (9, 16), (10, 11), (10, 14), (10, 16), (11, 14), (11, 17), (12, 13), (12, 15), (12, 16), (12, 19), (13, 16), (14, 15), (14, 16), (14, 17), (14, 18), (15, 16), (15, 18), (15, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[], 1, [5, 44], [[4, 5, 44]]⟩,
  ⟨[(0, 2)], 2, [30, 40], [[30, 31, 39], [39, 40, 44]]⟩,
  ⟨[], 1, [37, 42], [[37, 40, 42]]⟩,
  ⟨[(3, 4)], 1, [38, 41], [[37, 38, 41]]⟩,
  ⟨[(2, 5)], 2, [27, 29], [[28, 29, 38], [27, 28, 30]]⟩,
  ⟨[(3, 5)], 1, [9, 10], [[9, 10, 42]]⟩,
  ⟨[(0, 5)], 2, [3, 6], [[3, 5, 7], [6, 7, 10]]⟩,
  ⟨[(3, 6)], 1, [24, 26], [[24, 26, 29]]⟩,
  ⟨[(2, 7)], 1, [33, 34], [[33, 34, 41]]⟩,
  ⟨[(2, 7)], 2, [25, 32], [[25, 26, 36], [32, 34, 36]]⟩,
  ⟨[(0, 8)], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(2, 8)], 2, [13, 35], [[33, 35, 43], [12, 13, 43]]⟩,
  ⟨[(0, 9)], 1, [20, 21], [[20, 21, 32]]⟩,
  ⟨[(7, 9)], 2, [19, 22], [[19, 21, 23], [22, 23, 25]]⟩,
  ⟨[(0, 9), (7, 10)], 2, [16, 18], [[16, 17, 20], [17, 18, 35]]⟩,
  ⟨[(8, 9)], 2, [11, 14], [[14, 15, 18], [11, 13, 15]]⟩,
  ⟨[(0, 1), (1, 5), (2, 3), (4, 9), (5, 10), (6, 8), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[149833, 2181449, 290015561, 585, 71911753, 4, 33, 8521],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [24], [], [], [14], [], [], [14, 15], [], [9], [], [], [1], [], [], [0, 1], [], [2], [], [], [4], [], [4, 5], [], [], [], [13], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [2, 6], [0, 1, 3, 7, 8, 9], [2, 4, 5, 6, 10, 11], [0, 1, 3], [4, 5, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 19], [13, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [14, 15, 16], [8, 9], [23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0164


open D0164
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0164
namespace Bench.D0165
namespace D0165
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 14), (1, 19), (2, 3), (2, 12), (2, 14), (3, 4), (3, 12), (4, 5), (4, 12), (4, 15), (5, 6), (5, 15), (6, 7), (6, 13), (6, 15), (7, 8), (7, 13), (7, 17), (8, 9), (8, 17), (9, 10), (9, 16), (9, 17), (9, 18), (10, 11), (10, 16), (11, 16), (11, 19), (12, 13), (12, 14), (12, 15), (12, 18), (13, 15), (13, 17), (13, 18), (14, 16), (14, 18), (14, 19), (16, 18), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 41], [[4, 5, 41]]⟩,
  ⟨[(0, 2)], 2, [30, 39], [[39, 41, 43], [30, 31, 43]]⟩,
  ⟨[], 0, [37, 38, 44], [[37, 38, 44]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 44]]⟩,
  ⟨[(4, 7)], 1, [20, 21], [[20, 21, 37]]⟩,
  ⟨[(6, 7)], 2, [19, 22], [[19, 21, 23], [22, 23, 26]]⟩,
  ⟨[(5, 8)], 1, [32, 35], [[32, 35, 38]]⟩,
  ⟨[(3, 8)], 2, [33, 42], [[33, 35, 40], [39, 40, 42]]⟩,
  ⟨[(4, 8)], 2, [25], [[25, 27, 42]]⟩,
  ⟨[(0, 7), (4, 8)], 2, [3, 7], [[7, 8, 33], [3, 4, 8]]⟩,
  ⟨[(3, 8)], 1, [34, 36], [[32, 34, 36]]⟩,
  ⟨[(6, 8)], 2, [16, 18], [[17, 18, 36], [16, 17, 20]]⟩,
  ⟨[(2, 8), (4, 9)], 2, [24, 28], [[24, 25, 29], [28, 29, 30]]⟩,
  ⟨[(6, 9)], 1, [12, 13], [[12, 13, 34]]⟩,
  ⟨[(4, 9)], 2, [11, 14], [[11, 13, 15], [14, 15, 18]]⟩,
  ⟨[(3, 9), (4, 10)], 2, [6, 9], [[6, 7, 10], [9, 10, 12]]⟩,
  ⟨[(0, 1), (1, 7), (2, 9), (3, 10), (4, 10), (5, 10), (6, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 150089, 17, 8777, 38357577, 2181705, 139020873, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [24], [], [], [11], [], [0], [], [0, 1], [], [], [2], [], [], [2, 3], [], [8], [], [], [16], [], [], [16, 17], [], [], [5], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 7, 9], [10, 11], [0, 1, 4], [0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 18, 19, 20], [2, 3, 7], [8, 18], [8, 16, 17, 18, 19, 20], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20], [23, 24], [12], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24], [16, 17, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0165


open D0165
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0165
noncomputable def D0033seed1_0 := weave 18 Bench.D0033.init Bench.D0135.init
noncomputable def D0033seed1_1 := weave 18 Bench.D0136.init Bench.D0139.init
noncomputable def D0033seed1_2 := weave 18 Bench.D0140.init Bench.D0163.init
noncomputable def D0033seed1_3 := weave 18 Bench.D0164.init Bench.D0165.init
noncomputable def D0033seed2_0 := weave 19 D0033seed1_0 D0033seed1_1
noncomputable def D0033seed2_1 := weave 19 D0033seed1_2 D0033seed1_3
noncomputable def D0033seed3_0 := weave 20 D0033seed2_0 D0033seed2_1
theorem D0033v0 : Verified Wide12x3.dims Wide12x3.wires D0033seed3_0 0 D0033seed3_0 := start _ _ _
theorem D0033ck9 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 9 D0033seed3_0 = true := by decide +kernel
theorem D0033v9 : Verified Wide12x3.dims Wide12x3.wires D0033seed3_0 9 (validMask Wide12x3.dims) := chunk_verified (n:=9) Wide12x3.good Wide12x3.perm D0033v0 D0033ck9
theorem D0033split3_0 : Full Wide12x2.dims Wide12x2.wires D0033seed2_0 9 ∧ Full Wide12x2.dims Wide12x2.wires D0033seed2_1 9 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0033v9
theorem D0033split2_0 : Full Wide12x1.dims Wide12x1.wires D0033seed1_0 9 ∧ Full Wide12x1.dims Wide12x1.wires D0033seed1_1 9 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0033split3_0.1
theorem D0033split2_1 : Full Wide12x1.dims Wide12x1.wires D0033seed1_2 9 ∧ Full Wide12x1.dims Wide12x1.wires D0033seed1_3 9 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0033split3_0.2
theorem D0033split1_0 : Full gs net Bench.D0033.init 9 ∧ Full gs net Bench.D0135.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0033split2_0.1
theorem D0033split1_1 : Full gs net Bench.D0136.init 9 ∧ Full gs net Bench.D0139.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0033split2_0.2
theorem D0033split1_2 : Full gs net Bench.D0140.init 9 ∧ Full gs net Bench.D0163.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0033split2_1.1
theorem D0033split1_3 : Full gs net Bench.D0164.init 9 ∧ Full gs net Bench.D0165.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0033split2_1.2
theorem Bench.D0033.result : Certified Bench.D0033.D0033.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0033.program_ok routing D0033split1_0.1
#print axioms Bench.D0033.result
theorem Bench.D0135.result : Certified Bench.D0135.D0135.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0135.program_ok routing D0033split1_0.2
#print axioms Bench.D0135.result
theorem Bench.D0136.result : Certified Bench.D0136.D0136.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0136.program_ok routing D0033split1_1.1
#print axioms Bench.D0136.result
theorem Bench.D0139.result : Certified Bench.D0139.D0139.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0139.program_ok routing D0033split1_1.2
#print axioms Bench.D0139.result
theorem Bench.D0140.result : Certified Bench.D0140.D0140.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0140.program_ok routing D0033split1_2.1
#print axioms Bench.D0140.result
theorem Bench.D0163.result : Certified Bench.D0163.D0163.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0163.program_ok routing D0033split1_2.2
#print axioms Bench.D0163.result
theorem Bench.D0164.result : Certified Bench.D0164.D0164.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0164.program_ok routing D0033split1_3.1
#print axioms Bench.D0164.result
theorem Bench.D0165.result : Certified Bench.D0165.D0165.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0165.program_ok routing D0033split1_3.2
#print axioms Bench.D0165.result
