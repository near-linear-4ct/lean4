import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0194
namespace D0194
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 12), (1, 19), (2, 3), (2, 12), (3, 4), (3, 12), (3, 16), (3, 17), (4, 5), (4, 16), (4, 18), (5, 6), (5, 18), (6, 7), (6, 13), (6, 18), (7, 8), (7, 13), (7, 15), (8, 9), (8, 15), (9, 10), (9, 15), (9, 17), (9, 20), (10, 11), (10, 20), (10, 21), (11, 19), (11, 21), (12, 14), (12, 17), (12, 19), (13, 15), (13, 16), (13, 18), (14, 17), (14, 19), (14, 20), (14, 21), (15, 16), (15, 17), (16, 17), (16, 18), (17, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [40, 42, 48], [[40, 42, 48]]⟩,
  ⟨[(1, 2)], 1, [43, 50], [[42, 43, 50]]⟩,
  ⟨[(1, 3)], 1, [27, 28], [[27, 28, 48]]⟩,
  ⟨[(1, 3)], 2, [25, 31], [[25, 28, 30], [30, 31, 50]]⟩,
  ⟨[], 1, [29, 33], [[29, 31, 33]]⟩,
  ⟨[(2, 4)], 2, [32, 41], [[41, 43, 49], [32, 33, 49]]⟩,
  ⟨[(0, 4)], 2, [35, 36], [[34, 35, 40], [34, 36, 41]]⟩,
  ⟨[(0, 5)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(0, 4)], 2, [0, 4], [[4, 5, 36], [0, 2, 5]]⟩,
  ⟨[(1, 5)], 1, [26, 45], [[26, 27, 45]]⟩,
  ⟨[(5, 6)], 1, [23, 24], [[23, 24, 26]]⟩,
  ⟨[], 1, [20, 22], [[20, 22, 24]]⟩,
  ⟨[], 1, [21, 37], [[21, 22, 37]]⟩,
  ⟨[(5, 8)], 2, [38, 46], [[44, 45, 46], [37, 38, 44]]⟩,
  ⟨[(0, 9)], 1, [9, 11], [[9, 11, 35]]⟩,
  ⟨[(1, 10)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 9), (1, 10)], 2, [10], [[10, 11, 46]]⟩,
  ⟨[(8, 9)], 1, [39, 47], [[38, 39, 47]]⟩,
  ⟨[(8, 9)], 2, [8, 14], [[13, 14, 47], [8, 10, 13]]⟩,
  ⟨[(5, 9), (8, 10)], 2, [17, 19], [[17, 18, 21], [18, 19, 39]]⟩,
  ⟨[(8, 9)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(0, 4), (1, 4), (2, 4), (3, 5), (4, 9), (5, 10), (6, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 299337, 17179869201, 4362569, 1097, 2121, 16713, 4, 278040905, 2190643529],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [18], [], [8], [], [8, 9], [], [], [], [5], [], [], [0], [], [], [0, 1], [], [2], [], [], [14], [], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16], [], [], [25], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [24], [], [8, 9, 10], [17, 18], [2, 13], [0, 1, 3, 4, 5, 6], [0, 1, 3], [8, 9, 10, 20], [17, 18, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 27, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13], [7], [4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 25, 26, 27, 28, 29], [25, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0194


open D0194
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0194
namespace Bench.D0195
namespace D0195
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 12), (1, 14), (1, 20), (2, 3), (2, 12), (2, 17), (3, 4), (3, 17), (4, 5), (4, 17), (4, 18), (5, 6), (5, 16), (5, 18), (6, 7), (6, 16), (7, 8), (7, 13), (7, 14), (7, 16), (8, 9), (8, 13), (9, 10), (9, 13), (9, 19), (10, 11), (10, 19), (10, 21), (11, 20), (11, 21), (12, 14), (12, 16), (12, 17), (12, 18), (13, 14), (13, 15), (13, 19), (14, 15), (14, 16), (14, 20), (15, 19), (15, 20), (15, 21), (16, 18), (17, 18), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[], 1, [33, 50], [[32, 33, 50]]⟩,
  ⟨[], 1, [45, 46], [[45, 46, 50]]⟩,
  ⟨[(2, 3)], 1, [41, 43], [[41, 43, 45]]⟩,
  ⟨[(0, 3)], 2, [0, 5], [[0, 2, 6], [5, 6, 43]]⟩,
  ⟨[(0, 4)], 1, [38, 39], [[38, 39, 41]]⟩,
  ⟨[(2, 4)], 2, [40, 49], [[44, 46, 49], [39, 40, 44]]⟩,
  ⟨[(1, 4)], 2, [29, 30], [[29, 31, 33], [30, 31, 49]]⟩,
  ⟨[(1, 4)], 2, [26, 27], [[26, 28, 30], [27, 28, 40]]⟩,
  ⟨[(2, 5)], 1, [21, 22], [[21, 22, 38]]⟩,
  ⟨[(2, 6)], 2, [20, 24], [[20, 21, 25], [24, 25, 27]]⟩,
  ⟨[(2, 6)], 1, [23, 42], [[22, 23, 42]]⟩,
  ⟨[(0, 6)], 2, [4, 35], [[4, 5, 34], [34, 35, 42]]⟩,
  ⟨[], 1, [37, 47], [[35, 37, 47]]⟩,
  ⟨[(7, 8)], 1, [36, 48], [[36, 37, 48]]⟩,
  ⟨[(6, 9)], 2, [3, 9], [[3, 4, 8], [8, 9, 36]]⟩,
  ⟨[(6, 9)], 1, [13, 14], [[13, 14, 48]]⟩,
  ⟨[(6, 10)], 2, [7, 10], [[7, 9, 11], [10, 11, 13]]⟩,
  ⟨[(6, 9), (7, 10)], 2, [12, 16], [[16, 17, 47], [12, 14, 17]]⟩,
  ⟨[(0, 9)], 2, [15, 18], [[18, 19, 23], [15, 16, 19]]⟩,
  ⟨[(0, 3), (1, 8), (2, 6), (3, 7), (4, 7), (5, 9), (6, 10), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 2397321, 33, 549758211209, 70793, 521, 17545, 286561417, 4, 2232718473],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [24], [], [7], [], [], [4], [], [4, 5], [], [], [], [3], [], [1], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [0, 1], [], [14], [], [14, 15], [], [], [17], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [19], [11], [2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 8], [4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16], [], [14, 15, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 23], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [24, 25], [14, 15, 18, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 23, 24, 25, 26], [14, 15, 17, 18, 20, 21, 22], [2, 3], [4, 5, 6], [17, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0195


open D0195
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0195
namespace Bench.D0196
namespace D0196
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 14), (1, 2), (1, 14), (1, 21), (2, 3), (2, 13), (2, 21), (3, 4), (3, 13), (3, 16), (3, 17), (4, 5), (4, 16), (4, 18), (5, 6), (5, 18), (6, 7), (6, 12), (6, 18), (7, 8), (7, 12), (7, 15), (8, 9), (8, 15), (9, 10), (9, 15), (9, 17), (9, 20), (10, 11), (10, 20), (11, 14), (11, 20), (12, 15), (12, 16), (12, 18), (13, 17), (13, 19), (13, 21), (14, 19), (14, 20), (14, 21), (15, 16), (15, 17), (16, 17), (16, 18), (17, 19), (17, 20), (19, 20), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 39, 50], [[38, 39, 50]]⟩,
  ⟨[], 1, [40, 42], [[40, 42, 50]]⟩,
  ⟨[(1, 3)], 1, [7, 8], [[7, 8, 39]]⟩,
  ⟨[(1, 3)], 2, [3, 4], [[4, 5, 42], [3, 5, 8]]⟩,
  ⟨[(1, 4)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(0, 4)], 2, [12, 47], [[37, 38, 47], [10, 12, 37]]⟩,
  ⟨[(2, 4)], 2, [41, 48], [[47, 48, 49], [40, 41, 49]]⟩,
  ⟨[], 1, [28, 29], [[28, 29, 48]]⟩,
  ⟨[(5, 6)], 1, [27, 44], [[27, 28, 44]]⟩,
  ⟨[(2, 6)], 2, [11, 43], [[43, 44, 45], [11, 12, 45]]⟩,
  ⟨[(4, 7)], 1, [32, 33], [[32, 33, 41]]⟩,
  ⟨[(7, 8)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(1, 7)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(4, 7)], 1, [34, 35], [[34, 35, 43]]⟩,
  ⟨[], 1, [36, 46], [[35, 36, 46]]⟩,
  ⟨[(6, 8)], 2, [9, 15], [[9, 11, 14], [14, 15, 46]]⟩,
  ⟨[(7, 9)], 1, [22, 23], [[22, 23, 34]]⟩,
  ⟨[(2, 9)], 2, [21, 24], [[21, 23, 25], [24, 25, 27]]⟩,
  ⟨[(2, 9), (6, 10)], 2, [18, 20], [[19, 20, 36], [18, 19, 22]]⟩,
  ⟨[(7, 9)], 2, [13, 16], [[13, 15, 17], [16, 17, 20]]⟩,
  ⟨[(1, 9), (5, 10)], 2, [26, 30], [[30, 31, 33], [26, 29, 31]]⟩,
  ⟨[(0, 4), (1, 3), (2, 4), (3, 8), (4, 8), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[598601, 137, 4, 8725065, 2121, 4169, 33353, 274877907081, 556081737, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [13], [], [], [], [26], [], [24], [], [], [], [9], [], [], [2], [], [], [2, 3], [], [5], [], [], [6], [], [6, 7], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18], [], [], [1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1], [5, 8], [2, 3, 4, 9, 10, 11], [2, 3, 4], [23, 24], [], [26, 27], [13, 25, 26, 27, 28, 29], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [13, 25], [2, 3, 4, 5, 8, 9, 10, 11, 12], [2, 3, 4, 5, 8, 9, 10, 11, 12, 16, 17], [17], [9, 10], [22, 23, 24], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 22, 23, 24], [26, 27, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0196


open D0196
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0196
namespace Bench.D0197
namespace D0197
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 19), (1, 20), (2, 3), (2, 20), (3, 4), (3, 14), (3, 20), (4, 5), (4, 12), (4, 14), (4, 17), (5, 6), (5, 16), (5, 17), (6, 7), (6, 15), (6, 16), (7, 8), (7, 15), (8, 9), (8, 13), (8, 15), (9, 10), (9, 13), (10, 11), (10, 12), (10, 13), (10, 21), (11, 19), (11, 21), (12, 13), (12, 14), (12, 17), (12, 18), (12, 21), (13, 15), (13, 18), (14, 19), (14, 20), (14, 21), (15, 16), (15, 18), (16, 17), (16, 18), (17, 18), (19, 20), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [16, 17, 46], [[16, 17, 46]]⟩,
  ⟨[], 1, [47, 48], [[46, 47, 48]]⟩,
  ⟨[(0, 3)], 1, [15, 20], [[15, 16, 20]]⟩,
  ⟨[(2, 3)], 2, [19, 45], [[19, 20, 44], [44, 45, 47]]⟩,
  ⟨[(0, 4)], 1, [36, 37], [[36, 37, 48]]⟩,
  ⟨[(1, 5)], 2, [11, 12], [[12, 14, 36], [11, 14, 17]]⟩,
  ⟨[(0, 4), (1, 5)], 2, [34, 39], [[34, 37, 40], [39, 40, 45]]⟩,
  ⟨[(4, 5)], 1, [29, 30], [[29, 30, 34]]⟩,
  ⟨[(4, 6)], 1, [24, 25], [[24, 25, 39]]⟩,
  ⟨[(4, 7)], 2, [23, 26], [[23, 24, 27], [26, 27, 30]]⟩,
  ⟨[(1, 7)], 1, [13, 35], [[12, 13, 35]]⟩,
  ⟨[(5, 7)], 2, [31, 43], [[29, 31, 38], [35, 38, 43]]⟩,
  ⟨[], 1, [41, 50], [[41, 43, 50]]⟩,
  ⟨[(7, 8)], 2, [28, 32], [[28, 31, 33], [32, 33, 50]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(7, 9)], 2, [5, 42], [[41, 42, 49], [4, 5, 49]]⟩,
  ⟨[(5, 9)], 2, [8, 10], [[9, 10, 42], [8, 9, 13]]⟩,
  ⟨[(3, 9), (4, 10)], 2, [18, 21], [[21, 22, 25], [18, 19, 22]]⟩,
  ⟨[(4, 9), (5, 10)], 2, [3, 6], [[3, 5, 7], [6, 7, 10]]⟩,
  ⟨[(0, 7), (1, 9), (2, 10), (4, 7), (5, 10), (6, 7), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4425, 19171657, 585, 559433, 67913, 16713, 137438957897, 4, 33, 2225375561],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [8], [], [], [0], [], [], [0, 1], [], [], [5], [], [], [], [23], [], [], [27], [], [3], [], [], [2, 3], [], [16], [], [2, 3, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [16, 17], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [10], [2, 3, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [5, 15], [22], [], [2, 3, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3, 18], [2, 3, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 4, 6, 7, 8], [0, 1, 4], [2, 3, 5, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [25, 27], [22, 23, 24, 25, 26, 27, 28, 29], [23, 29], [22, 23, 24, 28, 29], [22, 24], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0197


open D0197
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0197
namespace Bench.D0213
namespace D0213
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 13), (1, 17), (1, 20), (2, 3), (2, 20), (3, 4), (3, 18), (3, 20), (4, 5), (4, 18), (5, 6), (5, 16), (5, 18), (6, 7), (6, 12), (6, 16), (7, 8), (7, 12), (7, 14), (8, 9), (8, 14), (9, 10), (9, 14), (9, 15), (10, 11), (10, 15), (11, 15), (11, 17), (12, 14), (12, 16), (12, 19), (13, 14), (13, 15), (13, 17), (13, 19), (13, 20), (14, 15), (14, 19), (15, 17), (16, 18), (16, 19), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 42], [[30, 31, 42]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 42]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 37], [0, 2, 5]]⟩,
  ⟨[], 1, [6, 39], [[4, 6, 39]]⟩,
  ⟨[], 1, [38, 47], [[38, 39, 47]]⟩,
  ⟨[(0, 5)], 2, [40, 41], [[35, 36, 40], [35, 38, 41]]⟩,
  ⟨[(1, 5)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[(4, 5)], 2, [25, 26], [[26, 27, 40], [25, 27, 29]]⟩,
  ⟨[(0, 6)], 1, [45, 46], [[45, 46, 47]]⟩,
  ⟨[(6, 7)], 1, [43, 44], [[43, 44, 45]]⟩,
  ⟨[(1, 7)], 2, [32, 33], [[33, 34, 44], [32, 34, 41]]⟩,
  ⟨[(7, 8)], 1, [21, 22], [[21, 22, 32]]⟩,
  ⟨[(7, 9)], 2, [17, 19], [[18, 19, 33], [17, 18, 21]]⟩,
  ⟨[(1, 8)], 2, [14, 16], [[15, 16, 43], [14, 15, 19]]⟩,
  ⟨[(0, 8), (7, 9)], 2, [20, 23], [[23, 24, 26], [20, 22, 24]]⟩,
  ⟨[(7, 9)], 1, [12, 13], [[12, 13, 16]]⟩,
  ⟨[(6, 9)], 2, [9, 11], [[9, 10, 13], [10, 11, 46]]⟩,
  ⟨[(3, 9)], 2, [3, 7], [[7, 8, 11], [3, 6, 8]]⟩,
  ⟨[(0, 2), (1, 9), (2, 10), (4, 6), (5, 10), (6, 9), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[283273, 17, 4346505, 143807113, 37513, 4, 1161, 17180152457, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [24], [], [], [1], [], [], [0, 1], [], [2], [], [], [2, 4], [], [], [8], [], [10], [], [], [6], [], [5, 6], [], [], [17], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [10, 11], [8, 9], [], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22], [23, 24], [0, 1, 2, 3, 4, 7, 8, 9, 12, 14, 15, 21, 22], [22], [5, 6, 16], [10, 11, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25], [2, 4, 7], [8, 9, 12], [2, 4, 7, 8, 9, 12, 14], [0, 1, 3], [0, 1, 2, 3, 4, 7, 8, 9, 12, 14, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0213


open D0213
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0213
namespace Bench.D0214
namespace D0214
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 19), (3, 4), (3, 14), (3, 19), (4, 5), (4, 14), (4, 18), (5, 6), (5, 18), (6, 7), (6, 15), (6, 18), (7, 8), (7, 15), (8, 9), (8, 12), (8, 15), (8, 16), (9, 10), (9, 12), (9, 13), (10, 11), (10, 13), (11, 13), (11, 20), (12, 13), (12, 16), (12, 17), (13, 17), (13, 20), (14, 15), (14, 16), (14, 17), (14, 18), (14, 19), (15, 16), (15, 18), (16, 17), (17, 19), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [39, 41, 45], [[39, 41, 45]]⟩,
  ⟨[(0, 2)], 1, [38, 44], [[38, 39, 44]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 44]]⟩,
  ⟨[], 1, [32, 35], [[32, 34, 35]]⟩,
  ⟨[(0, 4)], 2, [36, 47], [[35, 36, 46], [45, 46, 47]]⟩,
  ⟨[(3, 5)], 1, [22, 24], [[22, 24, 33]]⟩,
  ⟨[(2, 5)], 2, [23, 37], [[37, 38, 42], [23, 24, 42]]⟩,
  ⟨[(3, 6)], 1, [4, 5], [[4, 5, 47]]⟩,
  ⟨[(6, 7)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(1, 7)], 2, [6, 9], [[6, 7, 10], [9, 10, 41]]⟩,
  ⟨[], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(3, 8)], 2, [13, 43], [[12, 13, 40], [37, 40, 43]]⟩,
  ⟨[(6, 9)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(4, 9)], 2, [30], [[30, 31, 36]]⟩,
  ⟨[(0, 8), (2, 9)], 2, [21, 27], [[26, 27, 32], [21, 22, 26]]⟩,
  ⟨[(2, 8)], 2, [25, 28], [[25, 27, 29], [28, 29, 30]]⟩,
  ⟨[(0, 9)], 1, [11, 15], [[11, 13, 15]]⟩,
  ⟨[(6, 9)], 2, [14, 17], [[17, 18, 43], [14, 15, 18]]⟩,
  ⟨[(5, 9)], 2, [16, 19], [[19, 20, 23], [16, 17, 20]]⟩,
  ⟨[(0, 4), (2, 7), (4, 6), (6, 9), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4802889, 136923465, 585, 149833, 17385801, 17184672073, 8521, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [11], [], [17], [], [], [15, 17], [], [14], [], [], [4], [], [], [3, 4], [], [1], [], [], [0, 1], [], [], [8], [], [], [5], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [7, 8], [21], [], [7, 8, 24], [0, 1, 2, 3, 4, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4, 12, 13, 14], [0, 1, 2, 3, 4, 12, 13, 14, 19, 20], [0, 1, 2, 3, 4, 12, 13, 14, 19, 20, 21, 25, 26], [12, 14], [15, 16, 17], [0, 1, 20], [2, 3, 4], [21, 25], [0, 1, 2, 3, 4, 12, 13, 14, 15, 16, 17, 19, 20, 21, 25, 26, 27], [0, 1, 2, 3, 4, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27], [11, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0214


open D0214
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0214
namespace Bench.D0215
namespace D0215
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 17), (1, 20), (2, 3), (2, 19), (2, 20), (3, 4), (3, 19), (4, 5), (4, 12), (4, 19), (5, 6), (5, 12), (5, 13), (6, 7), (6, 13), (6, 14), (7, 8), (7, 14), (8, 9), (8, 14), (8, 16), (9, 10), (9, 15), (9, 16), (10, 11), (10, 15), (11, 15), (11, 17), (12, 13), (12, 18), (12, 19), (13, 14), (13, 18), (14, 16), (14, 18), (15, 16), (15, 17), (16, 17), (16, 18), (16, 20), (17, 20), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [11, 12, 15], [[11, 12, 15]]⟩,
  ⟨[], 1, [16, 32], [[15, 16, 32]]⟩,
  ⟨[(1, 3)], 1, [13, 34], [[12, 13, 34]]⟩,
  ⟨[(1, 3)], 2, [36, 45], [[33, 34, 45], [32, 33, 36]]⟩,
  ⟨[(3, 4)], 1, [35, 38], [[35, 36, 38]]⟩,
  ⟨[], 1, [37, 42], [[37, 38, 42]]⟩,
  ⟨[(3, 5)], 2, [43, 47], [[42, 43, 46], [45, 46, 47]]⟩,
  ⟨[(5, 6)], 1, [41, 44], [[41, 43, 44]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 44]]⟩,
  ⟨[(5, 7)], 2, [3, 7], [[3, 5, 8], [7, 8, 47]]⟩,
  ⟨[(1, 7)], 2, [6, 9], [[9, 10, 13], [6, 7, 10]]⟩,
  ⟨[(5, 8)], 1, [0, 2], [[0, 2, 4]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(6, 8)], 2, [30, 39], [[30, 31, 40], [39, 40, 41]]⟩,
  ⟨[(2, 8), (4, 9)], 2, [14, 19], [[14, 16, 18], [18, 19, 35]]⟩,
  ⟨[(3, 9)], 1, [23, 24], [[23, 24, 37]]⟩,
  ⟨[(3, 10)], 2, [17, 20], [[17, 19, 21], [20, 21, 23]]⟩,
  ⟨[(3, 9), (4, 10)], 2, [22, 26], [[26, 27, 39], [22, 24, 27]]⟩,
  ⟨[(2, 9)], 2, [25, 28], [[25, 26, 29], [28, 29, 30]]⟩,
  ⟨[(0, 6), (2, 7), (3, 5), (4, 6), (5, 8), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 68169, 543305, 72501833, 17975881, 4, 8589939273, 137, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [12], [], [], [], [15], [], [14], [], [], [13, 14], [], [27], [], [], [7], [], [], [4], [], [4, 5], [], [], [], [3], [], [0], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [26, 27], [], [13, 14, 25], [7, 8], [24, 26, 27], [4, 5, 6], [7, 8, 22, 24, 26, 27], [2, 3], [2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [4, 5, 6, 7, 8, 21, 22, 24, 26, 27], [4, 5, 6, 7, 8, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27], [12, 17], [13, 14, 23, 25], [13, 14, 15, 16, 20, 23, 25], [15, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0215


open D0215
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0215
namespace Bench.D0216
namespace D0216
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 18), (3, 4), (3, 18), (3, 19), (4, 5), (4, 17), (4, 19), (5, 6), (5, 17), (6, 7), (6, 16), (6, 17), (7, 8), (7, 16), (8, 9), (8, 12), (8, 16), (9, 10), (9, 12), (9, 14), (10, 11), (10, 14), (10, 15), (11, 15), (11, 20), (12, 13), (12, 14), (12, 16), (13, 14), (13, 15), (13, 16), (13, 17), (13, 19), (14, 15), (15, 18), (15, 19), (15, 20), (16, 17), (17, 19), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [41, 43, 47], [[41, 43, 47]]⟩,
  ⟨[(0, 2)], 1, [42, 46], [[41, 42, 46]]⟩,
  ⟨[(0, 3)], 1, [4, 5], [[4, 5, 47]]⟩,
  ⟨[(3, 4)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(0, 4)], 2, [6, 10], [[6, 7, 9], [9, 10, 46]]⟩,
  ⟨[(1, 5)], 1, [30, 31], [[30, 31, 43]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(3, 5)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(3, 5)], 1, [27, 29], [[27, 29, 30]]⟩,
  ⟨[], 1, [28, 40], [[28, 29, 40]]⟩,
  ⟨[(2, 6)], 2, [35, 39], [[35, 36, 40], [36, 39, 42]]⟩,
  ⟨[], 1, [38, 45], [[38, 39, 45]]⟩,
  ⟨[(7, 8)], 1, [37, 44], [[37, 38, 44]]⟩,
  ⟨[(6, 9)], 2, [33, 34], [[32, 34, 37], [32, 33, 35]]⟩,
  ⟨[(2, 9)], 2, [24, 25], [[25, 26, 33], [24, 26, 28]]⟩,
  ⟨[(1, 8), (7, 9)], 2, [8, 12], [[8, 10, 13], [12, 13, 45]]⟩,
  ⟨[(2, 8), (7, 9)], 2, [21, 23], [[22, 23, 34], [21, 22, 25]]⟩,
  ⟨[(7, 9)], 1, [11, 15], [[11, 12, 15]]⟩,
  ⟨[(6, 9)], 2, [14, 17], [[14, 15, 18], [17, 18, 44]]⟩,
  ⟨[(7, 9)], 2, [16, 19], [[16, 17, 20], [19, 20, 23]]⟩,
  ⟨[(0, 3), (1, 3), (2, 4), (3, 4), (4, 6), (5, 7), (6, 9), (7, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4802889, 4299770185, 69814601, 556353865, 149833, 4425, 17, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [19], [], [24], [], [22, 24], [], [], [], [7], [], [4], [], [], [2, 4], [], [0], [], [], [0, 1], [], [6], [], [], [10], [], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27], [], [6, 9], [0, 1, 5], [6, 9, 12], [6, 9, 10, 12, 15, 17], [0, 1, 5, 11], [0, 1, 2, 3, 4, 5, 11, 13], [0, 1, 2, 3, 4, 5, 7, 8, 11, 13, 14], [10, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 23, 24, 25, 26, 27], [2, 3, 4], [7, 8], [22, 23, 24], [19, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0216


open D0216
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0216
noncomputable def D0194seed1_0 := weave 18 Bench.D0194.init Bench.D0195.init
noncomputable def D0194seed1_1 := weave 18 Bench.D0196.init Bench.D0197.init
noncomputable def D0194seed1_2 := weave 18 Bench.D0213.init Bench.D0214.init
noncomputable def D0194seed1_3 := weave 18 Bench.D0215.init Bench.D0216.init
noncomputable def D0194seed2_0 := weave 19 D0194seed1_0 D0194seed1_1
noncomputable def D0194seed2_1 := weave 19 D0194seed1_2 D0194seed1_3
noncomputable def D0194seed3_0 := weave 20 D0194seed2_0 D0194seed2_1
theorem D0194v0 : Verified Wide12x3.dims Wide12x3.wires D0194seed3_0 0 D0194seed3_0 := start _ _ _
theorem D0194ck6 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 6 D0194seed3_0 = true := by decide +kernel
theorem D0194v6 : Verified Wide12x3.dims Wide12x3.wires D0194seed3_0 6 (validMask Wide12x3.dims) := chunk_verified (n:=6) Wide12x3.good Wide12x3.perm D0194v0 D0194ck6
theorem D0194split3_0 : Full Wide12x2.dims Wide12x2.wires D0194seed2_0 6 ∧ Full Wide12x2.dims Wide12x2.wires D0194seed2_1 6 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0194v6
theorem D0194split2_0 : Full Wide12x1.dims Wide12x1.wires D0194seed1_0 6 ∧ Full Wide12x1.dims Wide12x1.wires D0194seed1_1 6 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0194split3_0.1
theorem D0194split2_1 : Full Wide12x1.dims Wide12x1.wires D0194seed1_2 6 ∧ Full Wide12x1.dims Wide12x1.wires D0194seed1_3 6 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0194split3_0.2
theorem D0194split1_0 : Full gs net Bench.D0194.init 6 ∧ Full gs net Bench.D0195.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0194split2_0.1
theorem D0194split1_1 : Full gs net Bench.D0196.init 6 ∧ Full gs net Bench.D0197.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0194split2_0.2
theorem D0194split1_2 : Full gs net Bench.D0213.init 6 ∧ Full gs net Bench.D0214.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0194split2_1.1
theorem D0194split1_3 : Full gs net Bench.D0215.init 6 ∧ Full gs net Bench.D0216.init 6 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0194split2_1.2
theorem Bench.D0194.result : Certified Bench.D0194.D0194.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0194.program_ok routing D0194split1_0.1
#print axioms Bench.D0194.result
theorem Bench.D0195.result : Certified Bench.D0195.D0195.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0195.program_ok routing D0194split1_0.2
#print axioms Bench.D0195.result
theorem Bench.D0196.result : Certified Bench.D0196.D0196.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0196.program_ok routing D0194split1_1.1
#print axioms Bench.D0196.result
theorem Bench.D0197.result : Certified Bench.D0197.D0197.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0197.program_ok routing D0194split1_1.2
#print axioms Bench.D0197.result
theorem Bench.D0213.result : Certified Bench.D0213.D0213.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0213.program_ok routing D0194split1_2.1
#print axioms Bench.D0213.result
theorem Bench.D0214.result : Certified Bench.D0214.D0214.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0214.program_ok routing D0194split1_2.2
#print axioms Bench.D0214.result
theorem Bench.D0215.result : Certified Bench.D0215.D0215.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0215.program_ok routing D0194split1_3.1
#print axioms Bench.D0215.result
theorem Bench.D0216.result : Certified Bench.D0216.D0216.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0216.program_ok routing D0194split1_3.2
#print axioms Bench.D0216.result
