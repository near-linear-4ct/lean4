import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D5073
namespace D5073
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 14), (0, 17), (0, 20), (1, 2), (1, 17), (2, 3), (2, 15), (2, 17), (3, 4), (3, 15), (4, 5), (4, 12), (4, 13), (4, 15), (5, 6), (5, 13), (6, 7), (6, 13), (6, 18), (7, 8), (7, 16), (7, 18), (8, 9), (8, 16), (9, 10), (9, 16), (9, 19), (10, 11), (10, 12), (10, 14), (10, 19), (11, 14), (12, 13), (12, 14), (12, 15), (12, 18), (12, 19), (12, 20), (13, 18), (14, 20), (15, 17), (15, 20), (16, 18), (16, 19), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 37, 40], [[34, 37, 40]]⟩,
  ⟨[(0, 2)], 1, [13, 14], [[13, 14, 34]]⟩,
  ⟨[(2, 3)], 1, [15, 36], [[13, 15, 36]]⟩,
  ⟨[], 1, [39, 43], [[36, 39, 43]]⟩,
  ⟨[(4, 5)], 1, [35, 41], [[35, 39, 41]]⟩,
  ⟨[(1, 6)], 1, [38, 47], [[37, 38, 47]]⟩,
  ⟨[(5, 7)], 2, [31, 32], [[30, 32, 38], [30, 31, 35]]⟩,
  ⟨[(1, 7)], 1, [2, 4], [[2, 4, 41]]⟩,
  ⟨[(7, 8)], 1, [33], [[1, 2, 33]]⟩,
  ⟨[(6, 7)], 2, [29], [[29, 31, 33]]⟩,
  ⟨[(5, 7)], 1, [44, 45], [[44, 45, 47]]⟩,
  ⟨[(0, 8)], 1, [19, 20], [[19, 20, 40]]⟩,
  ⟨[(7, 8)], 2, [18, 22], [[22, 23, 44], [18, 20, 23]]⟩,
  ⟨[(2, 8), (7, 9)], 2, [12, 16], [[16, 17, 19], [12, 14, 17]]⟩,
  ⟨[(0, 8), (1, 9)], 2, [26, 27], [[27, 28, 45], [26, 28, 32]]⟩,
  ⟨[(4, 8), (6, 9)], 2, [3, 42], [[3, 4, 46], [42, 43, 46]]⟩,
  ⟨[(3, 9)], 1, [10, 11], [[10, 11, 15]]⟩,
  ⟨[(3, 9)], 2, [7, 9], [[7, 8, 11], [8, 9, 42]]⟩,
  ⟨[(8, 9)], 2, [0, 5], [[0, 3, 6], [5, 6, 9]]⟩,
  ⟨[(6, 9), (7, 10)], 2, [21, 24], [[21, 22, 25], [24, 25, 27]]⟩,
  ⟨[(0, 6), (1, 7), (2, 8), (4, 6), (5, 7), (6, 8), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9377, 17569, 4, 289, 4527265, 8, 1119393, 287642785, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [2], [], [], [2, 3], [], [4], [], [], [], [4, 6], [], [12], [], [11, 12], [], [], [], [14], [], [0], [], [0, 1], [], [], [0, 1, 9, 10, 11, 12, 13, 14, 15, 16, 20, 22, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27], [10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [26], [2, 3, 4, 5, 6, 7, 8, 19, 23, 24, 25], [4, 6, 25], [11, 12, 15, 26, 27], [0, 1, 9, 11, 12, 13, 14, 15, 16, 22, 26, 27], [2, 3, 4, 5, 6, 7, 8, 24, 25], [11, 12, 15], [19], [2, 3, 5], [2, 3, 5, 7, 8], [13, 14], [0, 1, 9], [7], [0, 1, 9, 13, 14, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5073


open D5073
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5073
namespace Bench.D5076
namespace D5076
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 12), (2, 13), (2, 18), (3, 4), (3, 13), (4, 5), (4, 13), (4, 14), (5, 6), (5, 14), (5, 15), (6, 7), (6, 15), (7, 8), (7, 12), (7, 15), (7, 16), (8, 9), (8, 16), (9, 10), (9, 16), (9, 17), (9, 20), (10, 11), (10, 20), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (16, 17), (17, 18), (17, 19), (17, 20), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [27, 28, 42], [[27, 28, 42]]⟩,
  ⟨[(1, 2)], 1, [29, 45], [[28, 29, 45]]⟩,
  ⟨[(1, 3)], 1, [37, 38], [[37, 38, 42]]⟩,
  ⟨[], 1, [39, 43], [[38, 39, 43]]⟩,
  ⟨[(1, 4)], 2, [46, 47], [[44, 45, 47], [43, 44, 46]]⟩,
  ⟨[(1, 5)], 1, [7, 9], [[7, 9, 39]]⟩,
  ⟨[(4, 5)], 2, [3, 5], [[4, 5, 46], [3, 4, 9]]⟩,
  ⟨[(3, 6)], 1, [21, 23], [[21, 23, 37]]⟩,
  ⟨[(0, 6)], 2, [20, 24], [[20, 23, 25], [24, 25, 27]]⟩,
  ⟨[(3, 7)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(1, 7)], 2, [33], [[32, 33, 47]]⟩,
  ⟨[(4, 7)], 1, [8, 34], [[7, 8, 34]]⟩,
  ⟨[], 1, [35, 40], [[34, 35, 40]]⟩,
  ⟨[(0, 9)], 2, [22, 41], [[35, 36, 41], [21, 22, 36]]⟩,
  ⟨[(2, 8), (4, 9)], 2, [26, 30], [[26, 29, 31], [30, 31, 33]]⟩,
  ⟨[(4, 9)], 1, [16, 17], [[16, 17, 41]]⟩,
  ⟨[(0, 10)], 2, [12, 13], [[12, 14, 16], [13, 14, 40]]⟩,
  ⟨[(0, 9), (2, 10)], 2, [15, 18], [[18, 19, 22], [15, 17, 19]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [6, 10], [[10, 11, 13], [6, 8, 11]]⟩,
  ⟨[(0, 1), (1, 5), (2, 9), (3, 10), (4, 5), (5, 9), (6, 7), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 265, 17481, 136265, 8688713, 286561353, 17, 4, 554996809],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [15], [], [], [], [20], [], [1], [], [0, 1], [], [], [4], [], [], [3], [], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12], [2, 3], [], [], [16], [], [16, 17], [], [], [], [7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [7, 8], [12], [0, 1, 5, 11, 12], [0, 1, 4, 5, 6, 9, 11, 12], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 18], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 16, 17, 18, 25, 27], [20, 21], [0, 1, 5], [4, 6], [16, 17, 27], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 16, 17, 18, 20, 21, 24, 25, 27], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27], [26], [15, 19], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5076


open D5076
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5076
namespace Bench.D5080
namespace D5080
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 14), (1, 19), (2, 3), (2, 12), (2, 14), (2, 15), (3, 4), (3, 15), (4, 5), (4, 15), (4, 20), (5, 6), (5, 20), (6, 7), (6, 16), (6, 17), (6, 20), (7, 8), (7, 17), (7, 21), (8, 9), (8, 21), (9, 10), (9, 18), (9, 21), (10, 11), (10, 12), (10, 13), (10, 18), (11, 13), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 19), (14, 19), (15, 16), (15, 20), (16, 17), (16, 20), (17, 18), (17, 21), (18, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [41, 42, 43], [[41, 42, 43]]⟩,
  ⟨[(0, 2)], 1, [35, 36], [[35, 36, 41]]⟩,
  ⟨[(1, 3)], 1, [33, 34], [[33, 34, 42]]⟩,
  ⟨[(2, 4)], 2, [29, 30], [[29, 31, 33], [30, 31, 35]]⟩,
  ⟨[(1, 4)], 1, [7, 8], [[7, 8, 36]]⟩,
  ⟨[(0, 4)], 2, [3, 5], [[4, 5, 43], [3, 4, 8]]⟩,
  ⟨[(2, 5)], 1, [2], [[1, 2, 34]]⟩,
  ⟨[(2, 4)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(0, 4)], 1, [9, 37], [[7, 9, 37]]⟩,
  ⟨[], 1, [38, 44], [[37, 38, 44]]⟩,
  ⟨[(5, 6)], 1, [39, 46], [[38, 39, 46]]⟩,
  ⟨[(1, 7)], 2, [32, 48], [[39, 40, 48], [30, 32, 40]]⟩,
  ⟨[], 1, [49, 50], [[48, 49, 50]]⟩,
  ⟨[(7, 8)], 1, [22, 23], [[22, 23, 49]]⟩,
  ⟨[(1, 9)], 2, [17, 18], [[17, 19, 22], [18, 19, 46]]⟩,
  ⟨[(5, 8)], 2, [20, 45], [[18, 20, 47], [44, 45, 47]]⟩,
  ⟨[(4, 9)], 1, [6, 11], [[6, 9, 11]]⟩,
  ⟨[(4, 9)], 2, [10, 14], [[10, 11, 13], [13, 14, 45]]⟩,
  ⟨[(8, 9)], 2, [12, 15], [[12, 14, 16], [15, 16, 20]]⟩,
  ⟨[(6, 9), (7, 10)], 2, [26, 28], [[27, 28, 50], [26, 27, 32]]⟩,
  ⟨[(1, 9)], 2, [21, 24], [[24, 25, 28], [21, 23, 25]]⟩,
  ⟨[(1, 2), (2, 4), (3, 8), (4, 6), (5, 7), (6, 7), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 2233635913, 17, 521, 300105, 562249, 153261129, 4, 17481, 8557641],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [20], [], [], [23], [], [], [8], [], [6, 8], [], [], [4], [], [], [], [4, 5], [], [11], [], [], [1], [], [], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [], [3], [25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 26], [23, 24], [19], [4, 5, 6, 7, 8, 9, 10, 18, 19], [4, 5, 6, 7, 8, 9, 10, 12, 17, 18, 19], [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 26, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 28, 29], [20, 22], [4, 5, 6, 7, 8, 9, 10], [6, 7, 8], [12], [4, 5, 9], [0, 1, 2, 11, 13, 14], [11, 13], [0, 1, 2]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5080


open D5080
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5080
namespace Bench.D5083
namespace D5083
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 16), (1, 19), (2, 3), (2, 12), (2, 16), (2, 17), (3, 4), (3, 17), (3, 20), (4, 5), (4, 20), (5, 6), (5, 18), (5, 20), (6, 7), (6, 12), (6, 13), (6, 18), (7, 8), (7, 13), (8, 9), (8, 13), (8, 14), (9, 10), (9, 14), (9, 15), (9, 21), (10, 11), (10, 21), (11, 19), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (15, 16), (15, 19), (15, 21), (16, 19), (17, 18), (17, 20), (18, 20), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [37, 38, 43], [[37, 38, 43]]⟩,
  ⟨[(0, 2)], 1, [36, 42], [[36, 37, 42]]⟩,
  ⟨[(1, 3)], 1, [7, 8], [[7, 8, 38]]⟩,
  ⟨[(3, 4)], 1, [9, 39], [[7, 9, 39]]⟩,
  ⟨[], 1, [40, 47], [[39, 40, 47]]⟩,
  ⟨[(5, 6)], 1, [19, 21], [[19, 21, 40]]⟩,
  ⟨[(2, 7)], 2, [20, 41], [[19, 20, 35], [35, 36, 41]]⟩,
  ⟨[(1, 7)], 1, [28, 29], [[28, 29, 42]]⟩,
  ⟨[(1, 8)], 2, [24, 25], [[25, 26, 41], [24, 26, 28]]⟩,
  ⟨[(5, 8)], 1, [48, 49], [[47, 48, 49]]⟩,
  ⟨[(2, 8)], 2, [15, 17], [[16, 17, 49], [15, 16, 21]]⟩,
  ⟨[(2, 8), (4, 9)], 2, [6, 12], [[6, 9, 11], [11, 12, 48]]⟩,
  ⟨[(5, 8), (6, 9)], 2, [18, 22], [[22, 23, 25], [18, 20, 23]]⟩,
  ⟨[(1, 9)], 1, [30, 45], [[29, 30, 45]]⟩,
  ⟨[(0, 9)], 2, [46, 50], [[44, 45, 50], [43, 44, 46]]⟩,
  ⟨[(3, 10)], 2, [3, 5], [[4, 5, 46], [3, 4, 8]]⟩,
  ⟨[(4, 9), (6, 10)], 2, [10, 13], [[10, 12, 14], [13, 14, 17]]⟩,
  ⟨[(3, 10)], 1, [33, 34], [[33, 34, 50]]⟩,
  ⟨[(10, 11)], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(6, 10)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(0, 9), (6, 10)], 2, [27, 31], [[27, 30, 32], [31, 32, 34]]⟩,
  ⟨[(0, 6), (1, 4), (2, 5), (3, 6), (4, 6), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 1090633, 71607369, 558146633, 17, 521, 74825, 4, 4169, 1095017545],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [2], [], [], [8], [], [], [14], [], [], [5], [], [], [5, 6], [], [5, 6, 14, 15, 16, 17, 18, 24, 25, 26], [], [17], [], [13], [], [12, 13], [], [], [20], [], [], [], [0], [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1], [5, 6, 14, 15, 16, 17, 18, 22, 24, 25, 26], [5, 6, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26], [5, 6, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28], [8, 27], [26], [5, 6, 14, 15, 16, 18, 25, 26], [12, 13, 19], [20, 21], [5, 6, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [11], [2, 7], [5, 6, 14, 15, 16, 18], [14, 15], [5, 6, 16], [2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5083


open D5083
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5083
namespace Bench.D5084
namespace D5084
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 19), (1, 20), (2, 3), (2, 20), (3, 4), (3, 12), (3, 16), (3, 17), (3, 20), (4, 5), (4, 17), (4, 21), (5, 6), (5, 21), (6, 7), (6, 18), (6, 21), (7, 8), (7, 12), (7, 13), (7, 18), (8, 9), (8, 13), (9, 10), (9, 13), (9, 14), (10, 11), (10, 14), (10, 15), (11, 15), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (15, 16), (15, 19), (16, 19), (16, 20), (17, 18), (17, 21), (18, 21), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [45, 46, 50], [[45, 46, 50]]⟩,
  ⟨[(0, 2)], 1, [43, 44], [[43, 44, 45]]⟩,
  ⟨[(2, 3)], 1, [37, 38], [[37, 38, 43]]⟩,
  ⟨[(1, 3)], 2, [9, 12], [[10, 12, 46], [9, 10, 38]]⟩,
  ⟨[(2, 4)], 1, [33, 34], [[33, 34, 44]]⟩,
  ⟨[], 1, [2], [[1, 2, 34]]⟩,
  ⟨[(0, 4)], 2, [0, 5], [[4, 5, 50], [0, 2, 4]]⟩,
  ⟨[(3, 5)], 1, [11, 39], [[9, 11, 39]]⟩,
  ⟨[], 1, [40, 47], [[39, 40, 47]]⟩,
  ⟨[], 1, [48, 49], [[47, 48, 49]]⟩,
  ⟨[(5, 8)], 2, [8, 15], [[14, 15, 48], [8, 11, 14]]⟩,
  ⟨[(2, 7), (3, 8)], 2, [3, 6], [[6, 7, 12], [3, 5, 7]]⟩,
  ⟨[(3, 8)], 1, [13, 17], [[13, 15, 17]]⟩,
  ⟨[(5, 8)], 2, [16, 19], [[16, 17, 20], [19, 20, 49]]⟩,
  ⟨[(1, 9)], 1, [36, 42], [[36, 37, 42]]⟩,
  ⟨[(0, 9)], 2, [30, 31], [[31, 32, 42], [30, 32, 33]]⟩,
  ⟨[(1, 9), (6, 10)], 2, [18, 22], [[22, 24, 40], [18, 19, 24]]⟩,
  ⟨[(0, 9)], 2, [23, 41], [[35, 36, 41], [22, 23, 35]]⟩,
  ⟨[(6, 9)], 2, [27, 28], [[28, 29, 41], [27, 29, 31]]⟩,
  ⟨[(6, 9)], 2, [21, 25], [[25, 26, 28], [21, 23, 26]]⟩,
  ⟨[(0, 4), (1, 7), (2, 3), (4, 5), (5, 8), (6, 8), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 8724809, 572858697, 4465172809, 1097, 2121, 598345, 4, 33, 33097],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [22], [], [], [15], [], [], [], [], [14, 15], [], [17], [], [], [13], [], [], [11, 13], [], [6, 7, 11, 12, 13, 16, 17, 18, 19, 20], [], [7], [], [1], [], [0, 1], [], [], [3], [], [9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29], [5, 6, 7, 11, 12, 13, 16, 17, 18, 19, 20], [0, 1, 2, 4, 5, 6, 7, 11, 12, 13, 16, 17, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 16, 17, 18, 19, 20], [26], [20], [11, 12, 13, 16, 17, 18, 19, 20], [0, 1, 2], [3, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 16, 17, 18, 19, 20, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29], [14, 15, 21, 22, 25, 29], [14, 15, 25], [11, 12, 13, 16, 17, 18], [16, 17], [11, 12, 13], [21, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5084


open D5084
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5084
namespace Bench.D5090
namespace D5090
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 12), (0, 18), (1, 2), (1, 12), (1, 13), (2, 3), (2, 13), (3, 4), (3, 13), (3, 14), (4, 5), (4, 14), (4, 15), (5, 6), (5, 15), (6, 7), (6, 15), (6, 16), (7, 8), (7, 16), (7, 19), (8, 9), (8, 19), (9, 10), (9, 17), (9, 19), (10, 11), (10, 17), (10, 18), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (15, 16), (16, 17), (16, 19), (17, 18), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 31], [[1, 3, 31]]⟩,
  ⟨[(0, 1)], 1, [2, 37], [[2, 3, 37]]⟩,
  ⟨[], 1, [36, 43], [[36, 37, 43]]⟩,
  ⟨[(0, 2)], 2, [28, 29], [[29, 30, 43], [28, 30, 31]]⟩,
  ⟨[(0, 3)], 1, [35, 41], [[35, 36, 41]]⟩,
  ⟨[], 1, [42, 44], [[41, 42, 44]]⟩,
  ⟨[(0, 4)], 2, [25, 27], [[26, 27, 44], [25, 26, 29]]⟩,
  ⟨[(3, 5)], 1, [34, 40], [[34, 35, 40]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 40]]⟩,
  ⟨[(0, 6)], 2, [17, 22], [[17, 19, 21], [21, 22, 42]]⟩,
  ⟨[(1, 7)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(5, 8)], 1, [33, 39], [[33, 34, 39]]⟩,
  ⟨[(5, 9)], 2, [6, 38], [[5, 6, 32], [32, 33, 38]]⟩,
  ⟨[(5, 9)], 1, [13, 14], [[13, 14, 39]]⟩,
  ⟨[(5, 10)], 2, [9, 10], [[9, 11, 13], [10, 11, 38]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [12, 15], [[15, 16, 18], [12, 14, 16]]⟩,
  ⟨[(1, 9), (3, 10)], 2, [20, 23], [[23, 24, 27], [20, 22, 24]]⟩,
  ⟨[(5, 9), (8, 10)], 2, [4, 7], [[4, 6, 8], [7, 8, 10]]⟩,
  ⟨[(0, 7), (1, 9), (2, 10), (3, 7), (4, 9), (5, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 65, 2193, 17041, 561809, 76714641, 8, 4362897],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [12], [], [], [0], [], [0, 1], [], [], [6], [], [], [5], [], [4, 5], [], [], [13], [], [], [3], [], [], [2, 3], [], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [9, 12], [0, 1, 7, 9, 10, 12], [0, 1, 6, 7, 8, 9, 10, 11, 12], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20], [24], [0, 1, 7], [6, 8], [4, 5, 15], [2, 3, 13, 14, 17, 19], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 23, 24], [2, 3, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5090


open D5090
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5090
namespace Bench.D5094
namespace D5094
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 16), (1, 19), (2, 3), (2, 16), (3, 4), (3, 12), (3, 15), (3, 16), (4, 5), (4, 15), (5, 6), (5, 14), (5, 15), (6, 7), (6, 13), (6, 14), (7, 8), (7, 13), (8, 9), (8, 12), (8, 13), (8, 18), (9, 10), (9, 18), (10, 11), (10, 18), (10, 20), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (16, 17), (16, 19), (17, 18), (17, 19), (17, 20), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [37, 38, 43], [[37, 38, 43]]⟩,
  ⟨[(1, 2)], 1, [23, 25], [[23, 25, 38]]⟩,
  ⟨[], 1, [22, 27], [[22, 25, 27]]⟩,
  ⟨[], 1, [26, 29], [[26, 27, 29]]⟩,
  ⟨[(1, 4)], 2, [30, 45], [[29, 30, 46], [43, 45, 46]]⟩,
  ⟨[(4, 5)], 1, [28, 32], [[28, 30, 32]]⟩,
  ⟨[(4, 5)], 2, [31, 44], [[31, 32, 47], [44, 45, 47]]⟩,
  ⟨[(0, 5)], 2, [36, 42], [[36, 37, 41], [41, 42, 44]]⟩,
  ⟨[(0, 6)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(0, 5)], 2, [0, 4], [[4, 5, 42], [0, 2, 5]]⟩,
  ⟨[(2, 6)], 1, [24, 33], [[23, 24, 33]]⟩,
  ⟨[], 1, [34, 39], [[33, 34, 39]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 39]]⟩,
  ⟨[(6, 9)], 2, [17, 20], [[17, 18, 21], [20, 21, 24]]⟩,
  ⟨[(7, 9)], 1, [35, 40], [[34, 35, 40]]⟩,
  ⟨[(6, 9)], 2, [14, 16], [[14, 15, 19], [15, 16, 40]]⟩,
  ⟨[(0, 9), (6, 10)], 2, [10, 11], [[9, 11, 36], [9, 10, 35]]⟩,
  ⟨[(2, 9)], 2, [3, 6], [[6, 7, 11], [3, 4, 7]]⟩,
  ⟨[(2, 9), (6, 10)], 2, [8, 12], [[12, 13, 16], [8, 10, 13]]⟩,
  ⟨[(0, 5), (1, 2), (2, 6), (3, 9), (4, 10), (6, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 282953, 37193, 1097, 17, 137438954057, 34754889, 4, 1146245449],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [15], [], [3], [], [], [], [2, 3], [], [1], [], [], [0, 1], [], [], [6], [], [9], [], [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13], [9, 10], [], [], [25], [], [24, 25], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [21], [0, 1, 5, 6, 7, 8, 11, 12], [0, 1, 5, 7, 8], [5], [2, 3, 4], [], [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 26], [6, 11], [0, 1, 7], [2, 3, 4, 17], [14, 15], [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 26, 27], [2, 3, 4, 14, 15, 17, 18], [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 22, 23, 24, 25, 26, 27], [22, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5094


open D5094
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5094
namespace Bench.D5099
namespace D5099
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 13), (0, 16), (1, 2), (1, 13), (2, 3), (2, 13), (2, 14), (3, 4), (3, 14), (3, 19), (4, 5), (4, 19), (5, 6), (5, 12), (5, 17), (5, 19), (6, 7), (6, 17), (7, 8), (7, 17), (7, 20), (8, 9), (8, 20), (9, 10), (9, 18), (9, 20), (10, 11), (10, 18), (11, 16), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 19), (13, 14), (14, 19), (15, 16), (15, 17), (15, 18), (15, 20), (16, 18), (17, 20), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 31], [[1, 4, 31]]⟩,
  ⟨[], 1, [32, 45], [[31, 32, 45]]⟩,
  ⟨[(0, 2)], 1, [2, 36], [[2, 4, 36]]⟩,
  ⟨[(0, 2)], 2, [35, 43], [[35, 36, 41], [41, 43, 45]]⟩,
  ⟨[], 1, [44, 47], [[43, 44, 47]]⟩,
  ⟨[(2, 4)], 2, [37, 46], [[42, 44, 46], [35, 37, 42]]⟩,
  ⟨[(3, 4)], 1, [16, 17], [[16, 17, 37]]⟩,
  ⟨[(4, 5)], 1, [18, 38], [[16, 18, 38]]⟩,
  ⟨[], 1, [34, 40], [[34, 38, 40]]⟩,
  ⟨[(0, 7)], 2, [3, 39], [[2, 3, 33], [33, 34, 39]]⟩,
  ⟨[(5, 7)], 1, [13, 14], [[13, 14, 18]]⟩,
  ⟨[(0, 7)], 2, [10, 11], [[11, 12, 40], [10, 12, 14]]⟩,
  ⟨[(5, 7)], 2, [7, 8], [[7, 9, 11], [8, 9, 39]]⟩,
  ⟨[(6, 7)], 2, [0, 5], [[0, 3, 6], [5, 6, 8]]⟩,
  ⟨[(2, 8)], 1, [27, 28], [[27, 28, 47]]⟩,
  ⟨[(1, 9)], 2, [26, 29], [[29, 30, 32], [26, 27, 30]]⟩,
  ⟨[(3, 9)], 1, [22, 23], [[22, 23, 46]]⟩,
  ⟨[(1, 9)], 2, [21, 24], [[21, 23, 25], [24, 25, 28]]⟩,
  ⟨[(1, 9), (4, 10)], 2, [15, 19], [[15, 17, 20], [19, 20, 22]]⟩,
  ⟨[(0, 7), (1, 2), (2, 6), (3, 5), (4, 7), (5, 9), (6, 10), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 545, 34359738372, 16, 140449, 153658529, 4257, 8955041],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [8], [], [8, 9], [], [], [10], [], [], [13], [], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [], [13, 14], [], [0], [], [0, 1], [], [], [2], [], [], [2, 3], [], [6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [5, 6], [15], [8, 9, 11, 15, 16], [], [25], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [8, 9, 10, 11, 12, 15, 16, 17], [8, 9, 11], [10, 12], [23, 25], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 4], [2, 3, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5099


open D5099
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5099
noncomputable def D5073seed1_0 := weave 18 Bench.D5073.init Bench.D5076.init
noncomputable def D5073seed1_1 := weave 18 Bench.D5080.init Bench.D5083.init
noncomputable def D5073seed1_2 := weave 18 Bench.D5084.init Bench.D5090.init
noncomputable def D5073seed1_3 := weave 18 Bench.D5094.init Bench.D5099.init
noncomputable def D5073seed2_0 := weave 19 D5073seed1_0 D5073seed1_1
noncomputable def D5073seed2_1 := weave 19 D5073seed1_2 D5073seed1_3
noncomputable def D5073seed3_0 := weave 20 D5073seed2_0 D5073seed2_1
theorem D5073v0 : Verified Wide12x3.dims Wide12x3.wires D5073seed3_0 0 D5073seed3_0 := start _ _ _
theorem D5073ck9 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 9 D5073seed3_0 = true := by decide +kernel
theorem D5073v9 : Verified Wide12x3.dims Wide12x3.wires D5073seed3_0 9 (validMask Wide12x3.dims) := chunk_verified (n:=9) Wide12x3.good Wide12x3.perm D5073v0 D5073ck9
theorem D5073split3_0 : Full Wide12x2.dims Wide12x2.wires D5073seed2_0 9 ∧ Full Wide12x2.dims Wide12x2.wires D5073seed2_1 9 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D5073v9
theorem D5073split2_0 : Full Wide12x1.dims Wide12x1.wires D5073seed1_0 9 ∧ Full Wide12x1.dims Wide12x1.wires D5073seed1_1 9 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D5073split3_0.1
theorem D5073split2_1 : Full Wide12x1.dims Wide12x1.wires D5073seed1_2 9 ∧ Full Wide12x1.dims Wide12x1.wires D5073seed1_3 9 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D5073split3_0.2
theorem D5073split1_0 : Full gs net Bench.D5073.init 9 ∧ Full gs net Bench.D5076.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5073split2_0.1
theorem D5073split1_1 : Full gs net Bench.D5080.init 9 ∧ Full gs net Bench.D5083.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5073split2_0.2
theorem D5073split1_2 : Full gs net Bench.D5084.init 9 ∧ Full gs net Bench.D5090.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5073split2_1.1
theorem D5073split1_3 : Full gs net Bench.D5094.init 9 ∧ Full gs net Bench.D5099.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5073split2_1.2
theorem Bench.D5073.result : Certified Bench.D5073.D5073.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5073.program_ok routing D5073split1_0.1
#print axioms Bench.D5073.result
theorem Bench.D5076.result : Certified Bench.D5076.D5076.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5076.program_ok routing D5073split1_0.2
#print axioms Bench.D5076.result
theorem Bench.D5080.result : Certified Bench.D5080.D5080.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5080.program_ok routing D5073split1_1.1
#print axioms Bench.D5080.result
theorem Bench.D5083.result : Certified Bench.D5083.D5083.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5083.program_ok routing D5073split1_1.2
#print axioms Bench.D5083.result
theorem Bench.D5084.result : Certified Bench.D5084.D5084.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5084.program_ok routing D5073split1_2.1
#print axioms Bench.D5084.result
theorem Bench.D5090.result : Certified Bench.D5090.D5090.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5090.program_ok routing D5073split1_2.2
#print axioms Bench.D5090.result
theorem Bench.D5094.result : Certified Bench.D5094.D5094.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5094.program_ok routing D5073split1_3.1
#print axioms Bench.D5094.result
theorem Bench.D5099.result : Certified Bench.D5099.D5099.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5099.program_ok routing D5073split1_3.2
#print axioms Bench.D5099.result
