import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D1663
namespace D1663
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 12), (1, 13), (1, 20), (2, 3), (2, 13), (3, 4), (3, 13), (3, 15), (4, 5), (4, 15), (4, 16), (5, 6), (5, 16), (6, 7), (6, 14), (6, 16), (7, 8), (7, 14), (7, 19), (8, 9), (8, 18), (8, 19), (9, 10), (9, 17), (9, 18), (10, 11), (10, 17), (11, 17), (11, 20), (12, 13), (12, 17), (12, 18), (12, 20), (13, 14), (13, 15), (13, 18), (13, 19), (14, 15), (14, 16), (14, 19), (15, 16), (17, 18), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [39, 40, 47], [[39, 40, 47]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 47]]⟩,
  ⟨[], 1, [20, 22], [[20, 22, 25]]⟩,
  ⟨[(1, 3)], 2, [21, 37], [[37, 40, 43], [21, 22, 43]]⟩,
  ⟨[(0, 4)], 1, [33, 35], [[33, 35, 39]]⟩,
  ⟨[], 1, [34, 45], [[34, 35, 45]]⟩,
  ⟨[(5, 6)], 1, [36, 46], [[34, 36, 46]]⟩,
  ⟨[(4, 7)], 2, [5, 6], [[4, 6, 36], [4, 5, 33]]⟩,
  ⟨[(4, 7)], 1, [31, 32], [[31, 32, 46]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(4, 7)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(0, 7)], 1, [38, 41], [[37, 38, 41]]⟩,
  ⟨[(3, 8)], 1, [17, 18], [[17, 18, 21]]⟩,
  ⟨[(3, 8)], 2, [19, 44], [[41, 42, 44], [18, 19, 42]]⟩,
  ⟨[(2, 8), (5, 9)], 2, [23, 27], [[23, 24, 28], [27, 28, 45]]⟩,
  ⟨[(4, 8)], 2, [26, 29], [[26, 27, 30], [29, 30, 31]]⟩,
  ⟨[(6, 9)], 1, [3, 8], [[3, 5, 8]]⟩,
  ⟨[(7, 9)], 2, [7, 11], [[10, 11, 38], [7, 8, 10]]⟩,
  ⟨[(5, 9)], 2, [9, 14], [[9, 11, 13], [13, 14, 44]]⟩,
  ⟨[(2, 9)], 2, [12, 15], [[15, 16, 19], [12, 14, 16]]⟩,
  ⟨[(1, 7), (2, 5), (3, 5), (4, 9), (5, 10), (6, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 33, 299657, 2185, 17033, 143823497, 17994377, 4362889, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [15], [], [6], [], [5, 6], [], [], [2], [], [], [1], [], [], [0, 1], [], [13], [], [], [], [25], [], [], [9], [], [7], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [19], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 19, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 19, 22, 23, 24, 25, 26, 27], [15, 18], [0, 1, 2, 3, 4, 5, 6, 11, 12, 14], [4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 23, 24], [0, 1, 2, 3, 11, 12], [0, 1, 12], [13, 24], [2, 3], [9, 10], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [25, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1663


open D1663
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1663
namespace Bench.D1664
namespace D1664
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 18), (1, 19), (2, 3), (2, 19), (3, 4), (3, 12), (3, 16), (3, 19), (4, 5), (4, 12), (4, 14), (5, 6), (5, 14), (6, 7), (6, 13), (6, 14), (7, 8), (7, 13), (7, 17), (8, 9), (8, 17), (9, 10), (9, 17), (9, 20), (10, 11), (10, 15), (10, 20), (11, 15), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 20), (13, 14), (13, 17), (15, 16), (15, 18), (15, 20), (16, 18), (16, 19), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [28, 29, 31], [[28, 29, 31]]⟩,
  ⟨[(1, 2)], 1, [30, 43], [[29, 30, 43]]⟩,
  ⟨[], 1, [35, 38], [[35, 38, 43]]⟩,
  ⟨[(3, 4)], 1, [36, 41], [[35, 36, 41]]⟩,
  ⟨[(1, 4)], 2, [32, 44], [[31, 32, 42], [41, 42, 44]]⟩,
  ⟨[], 1, [45, 47], [[44, 45, 47]]⟩,
  ⟨[(1, 6)], 2, [9, 11], [[10, 11, 45], [9, 10, 36]]⟩,
  ⟨[(4, 6)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(1, 5)], 2, [0, 5], [[0, 2, 4], [4, 5, 47]]⟩,
  ⟨[(3, 6)], 1, [37, 46], [[37, 38, 46]]⟩,
  ⟨[(1, 7)], 1, [8, 13], [[8, 9, 13]]⟩,
  ⟨[], 1, [14, 34], [[13, 14, 34]]⟩,
  ⟨[(6, 8)], 2, [39, 40], [[33, 34, 39], [33, 37, 40]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 40]]⟩,
  ⟨[(8, 10)], 2, [17, 19], [[17, 18, 21], [18, 19, 39]]⟩,
  ⟨[(1, 9), (2, 10)], 2, [25, 26], [[25, 27, 30], [26, 27, 46]]⟩,
  ⟨[(2, 9), (6, 10)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(3, 9), (4, 10)], 2, [3, 6], [[3, 5, 7], [6, 7, 11]]⟩,
  ⟨[(6, 9), (8, 10)], 2, [20, 23], [[23, 24, 26], [20, 22, 24]]⟩,
  ⟨[(0, 5), (1, 6), (2, 8), (3, 7), (4, 7), (5, 7), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 299337, 16713, 580030793, 1097, 4362569, 4, 33, 143823177],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [16], [], [], [2], [], [], [], [2, 3], [], [14], [], [], [4], [], [], [4, 5], [], [8], [], [], [1], [], [0, 1], [], [], [], [6], [27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [4, 5, 9, 11, 13, 14], [13, 14], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 25, 26], [20], [4, 5, 8, 9, 10, 11, 12, 13, 14], [0, 1, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15], [4, 5, 9], [8, 10], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26], [6, 26], [2, 3, 16, 17, 19, 21], [2, 3, 19], [0, 1, 7], [16, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1664


open D1664
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1664
namespace Bench.D1667
namespace D1667
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 16), (1, 20), (2, 3), (2, 15), (2, 16), (3, 4), (3, 14), (3, 15), (4, 5), (4, 13), (4, 14), (5, 6), (5, 13), (5, 19), (6, 7), (6, 19), (7, 8), (7, 18), (7, 19), (8, 9), (8, 12), (8, 18), (9, 10), (9, 12), (9, 17), (10, 11), (10, 17), (11, 17), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 18), (13, 19), (14, 15), (15, 16), (16, 17), (16, 20), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 36, 43], [[35, 36, 43]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 43]]⟩,
  ⟨[(0, 3)], 1, [34, 42], [[34, 35, 42]]⟩,
  ⟨[(2, 3)], 2, [6, 10], [[6, 7, 11], [10, 11, 42]]⟩,
  ⟨[(1, 4)], 1, [37, 44], [[36, 37, 44]]⟩,
  ⟨[], 1, [45, 46], [[44, 45, 46]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 46]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(5, 6)], 2, [0, 4], [[4, 5, 45], [0, 2, 5]]⟩,
  ⟨[(0, 6)], 2, [3], [[3, 4, 8]]⟩,
  ⟨[(2, 6)], 1, [33, 39], [[33, 34, 39]]⟩,
  ⟨[(6, 7)], 1, [38, 40], [[33, 38, 40]]⟩,
  ⟨[(7, 8)], 1, [24, 25], [[24, 25, 38]]⟩,
  ⟨[(4, 9)], 2, [23, 28], [[23, 24, 27], [27, 28, 37]]⟩,
  ⟨[(4, 9)], 1, [20, 21], [[20, 21, 25]]⟩,
  ⟨[(7, 9)], 2, [22, 41], [[40, 41, 47], [21, 22, 47]]⟩,
  ⟨[(4, 9), (5, 10)], 2, [26, 29], [[26, 28, 30], [29, 30, 31]]⟩,
  ⟨[(1, 9), (6, 10)], 2, [9, 13], [[13, 14, 39], [9, 10, 14]]⟩,
  ⟨[(5, 9)], 2, [12, 17], [[16, 17, 41], [12, 13, 16]]⟩,
  ⟨[(4, 9)], 2, [15, 18], [[15, 17, 19], [18, 19, 22]]⟩,
  ⟨[(1, 2), (2, 3), (3, 5), (5, 9), (6, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18125385, 8777, 1097, 137, 17, 278172233, 2396745, 135753, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [18], [], [], [16], [], [], [23], [], [], [5], [], [3], [], [], [0], [], [], [0, 1], [], [], [10], [], [11], [], [], [6], [6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 8, 9, 10, 13, 14], [0, 1, 2, 3, 4, 5, 8, 9, 10, 13, 14, 15], [0, 1, 2, 3, 4, 5, 8, 9, 10, 13, 14, 15, 23, 24, 25], [0, 1, 2, 3, 4, 5, 8, 9, 10, 13, 14, 15, 16, 23, 24, 25, 26, 27], [11, 12], [10, 13], [4, 5], [0, 1, 2, 3, 8, 9], [2, 3], [23, 24], [16, 26], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24, 25, 26, 27], [17, 18], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27], [0, 1, 9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1667


open D1667
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1667
namespace Bench.D1669
namespace D1669
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 13), (1, 19), (1, 20), (2, 3), (2, 13), (3, 4), (3, 13), (3, 17), (4, 5), (4, 16), (4, 17), (5, 6), (5, 16), (6, 7), (6, 15), (6, 16), (7, 8), (7, 14), (7, 15), (8, 9), (8, 14), (9, 10), (9, 12), (9, 14), (9, 18), (10, 11), (10, 18), (11, 18), (11, 20), (12, 14), (12, 17), (12, 18), (12, 19), (13, 17), (13, 19), (14, 15), (14, 17), (15, 16), (15, 17), (16, 17), (17, 19), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[(0, 1)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[(0, 2)], 1, [31, 46], [[31, 32, 46]]⟩,
  ⟨[(0, 2)], 2, [5, 45], [[45, 46, 47], [5, 6, 47]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 45]]⟩,
  ⟨[], 1, [34, 44], [[34, 36, 44]]⟩,
  ⟨[(2, 4)], 2, [4, 37], [[37, 38, 44], [4, 5, 38]]⟩,
  ⟨[(2, 5)], 1, [33, 40], [[33, 34, 40]]⟩,
  ⟨[(3, 6)], 2, [27, 28], [[26, 27, 33], [26, 28, 35]]⟩,
  ⟨[(3, 6)], 1, [39, 42], [[39, 40, 42]]⟩,
  ⟨[], 1, [41, 43], [[41, 42, 43]]⟩,
  ⟨[], 1, [13, 14], [[13, 14, 43]]⟩,
  ⟨[(2, 8)], 2, [9, 10], [[10, 11, 37], [9, 11, 14]]⟩,
  ⟨[(0, 8), (3, 9)], 2, [25, 29], [[25, 28, 30], [29, 30, 31]]⟩,
  ⟨[(6, 9)], 1, [21, 22], [[21, 22, 39]]⟩,
  ⟨[(5, 10)], 2, [20, 23], [[20, 21, 24], [23, 24, 27]]⟩,
  ⟨[(5, 9), (7, 10)], 2, [17, 19], [[18, 19, 41], [17, 18, 22]]⟩,
  ⟨[(3, 9), (4, 10)], 2, [3, 7], [[3, 4, 8], [7, 8, 10]]⟩,
  ⟨[(2, 9), (4, 10)], 2, [12, 15], [[15, 16, 19], [12, 13, 16]]⟩,
  ⟨[(0, 1), (1, 2), (2, 4), (3, 4), (4, 9), (5, 10), (6, 9), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[76714633, 17, 2265737, 299657, 8841, 2185, 278041225, 33, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [26], [], [2], [], [2, 3], [], [], [], [12], [], [1], [], [], [0, 1], [], [], [5], [], [6], [], [], [6, 7], [], [], [9], [9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [6, 7, 16], [0, 1, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 18], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21], [2, 3, 11], [20], [5, 8], [0, 1, 4, 5, 8, 12, 13, 14, 15], [0, 1, 4], [0, 1, 4, 12, 13, 14], [12, 13], [2, 3, 11, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26], [24, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1669


open D1669
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1669
namespace Bench.D1671
namespace D1671
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 17), (1, 19), (1, 20), (2, 3), (2, 15), (2, 17), (3, 4), (3, 15), (3, 16), (4, 5), (4, 16), (5, 6), (5, 12), (5, 16), (6, 7), (6, 12), (7, 8), (7, 12), (7, 13), (8, 9), (8, 13), (8, 18), (9, 10), (9, 14), (9, 18), (10, 11), (10, 14), (11, 14), (11, 20), (12, 13), (12, 16), (13, 15), (13, 16), (13, 17), (13, 18), (13, 19), (14, 18), (14, 19), (14, 20), (15, 16), (15, 17), (17, 19), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[], 1, [31, 42], [[31, 32, 42]]⟩,
  ⟨[], 1, [41, 47], [[41, 42, 47]]⟩,
  ⟨[(0, 2)], 2, [0, 5], [[5, 6, 47], [0, 2, 6]]⟩,
  ⟨[(1, 3)], 1, [29, 30], [[29, 30, 31]]⟩,
  ⟨[(0, 4)], 1, [40, 46], [[40, 41, 46]]⟩,
  ⟨[(0, 5)], 2, [26, 28], [[26, 27, 30], [27, 28, 40]]⟩,
  ⟨[], 1, [23, 25], [[23, 25, 28]]⟩,
  ⟨[(0, 5)], 2, [24, 39], [[38, 39, 46], [24, 25, 38]]⟩,
  ⟨[(1, 5)], 2, [4, 37], [[37, 39, 45], [4, 5, 45]]⟩,
  ⟨[(5, 6)], 1, [3, 9], [[3, 4, 9]]⟩,
  ⟨[(5, 6)], 2, [8, 35], [[8, 9, 44], [35, 37, 44]]⟩,
  ⟨[(6, 7)], 1, [7, 11], [[7, 8, 11]]⟩,
  ⟨[(6, 7)], 2, [12, 36], [[11, 12, 43], [35, 36, 43]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 36]]⟩,
  ⟨[(1, 9)], 2, [20, 21], [[21, 22, 33], [20, 22, 24]]⟩,
  ⟨[(7, 9)], 1, [10, 14], [[10, 12, 14]]⟩,
  ⟨[(1, 9)], 2, [13, 16], [[13, 14, 17], [16, 17, 34]]⟩,
  ⟨[(7, 9)], 2, [15, 18], [[18, 19, 21], [15, 16, 19]]⟩,
  ⟨[(0, 2), (1, 5), (2, 6), (3, 5), (4, 7), (5, 9), (6, 10), (7, 8), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[74889, 4498569, 143959177, 265, 4233, 17, 34907273, 33, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [24], [], [], [13], [], [10], [], [], [4], [], [], [2, 4], [], [1], [], [0, 1], [], [], [6], [], [], [], [18], [], [19], [19, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 5], [2, 3, 4], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10], [0, 1, 2, 3, 4, 5, 7], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13], [6, 17], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15], [18, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25], [8, 10], [11, 13], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1671


open D1671
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1671
namespace Bench.D1675
namespace D1675
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 20), (1, 21), (2, 3), (2, 20), (3, 4), (3, 14), (3, 17), (3, 20), (4, 5), (4, 13), (4, 14), (5, 6), (5, 13), (6, 7), (6, 13), (6, 18), (7, 8), (7, 18), (8, 9), (8, 16), (8, 17), (8, 18), (9, 10), (9, 16), (10, 11), (10, 12), (10, 16), (10, 19), (11, 19), (11, 21), (12, 15), (12, 16), (12, 17), (12, 19), (13, 14), (13, 18), (14, 17), (14, 18), (15, 17), (15, 19), (15, 20), (15, 21), (16, 17), (17, 18), (17, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 36, 46], [[35, 36, 46]]⟩,
  ⟨[(1, 2)], 1, [34, 42], [[34, 36, 42]]⟩,
  ⟨[(0, 3)], 1, [29, 30], [[29, 30, 35]]⟩,
  ⟨[(2, 4)], 2, [31, 43], [[29, 31, 37], [34, 37, 43]]⟩,
  ⟨[(3, 4)], 1, [28, 32], [[28, 31, 32]]⟩,
  ⟨[(3, 4)], 2, [33, 45], [[43, 45, 49], [32, 33, 49]]⟩,
  ⟨[(4, 5)], 1, [2], [[1, 2, 33]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(4, 5)], 2, [4, 44], [[4, 5, 50], [44, 45, 50]]⟩,
  ⟨[(0, 5)], 2, [48], [[42, 44, 48]]⟩,
  ⟨[(2, 5)], 1, [26, 27], [[26, 27, 30]]⟩,
  ⟨[(1, 5)], 2, [22, 24], [[22, 23, 27], [23, 24, 46]]⟩,
  ⟨[(0, 6)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(2, 6)], 2, [6, 10], [[6, 7, 11], [10, 11, 48]]⟩,
  ⟨[], 1, [9, 40], [[9, 10, 40]]⟩,
  ⟨[(7, 8)], 1, [8, 14], [[8, 9, 14]]⟩,
  ⟨[(7, 9)], 1, [41, 47], [[40, 41, 47]]⟩,
  ⟨[(7, 10)], 2, [13, 39], [[38, 39, 41], [13, 14, 38]]⟩,
  ⟨[(0, 9), (7, 10)], 2, [25], [[24, 25, 47]]⟩,
  ⟨[(7, 9)], 1, [18, 19], [[18, 19, 39]]⟩,
  ⟨[(0, 10)], 2, [12, 15], [[15, 16, 18], [12, 13, 16]]⟩,
  ⟨[(0, 9), (7, 10)], 2, [17, 20], [[17, 19, 21], [20, 21, 25]]⟩,
  ⟨[(0, 4), (1, 2), (2, 6), (3, 8), (5, 7), (6, 9), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[609390921, 8521, 585, 17789260105, 9605449, 1097, 561481, 2220003657, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [20], [], [13], [], [], [], [11, 13], [], [], [9], [], [3], [], [2, 3], [], [], [0], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1], [], [14], [], [], [14, 16], [], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29], [], [14, 16, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 27, 29], [25], [7, 9], [2, 3, 4], [10], [2, 3, 4, 6, 7, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 27, 28, 29], [25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15], [2, 3, 4, 6, 7, 8, 9, 10], [11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 25, 26, 27, 28, 29], [18, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1675


open D1675
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1675
namespace Bench.D1676
namespace D1676
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 12), (1, 21), (2, 3), (2, 12), (2, 14), (2, 16), (3, 4), (3, 14), (4, 5), (4, 14), (4, 17), (4, 18), (5, 6), (5, 17), (5, 20), (6, 7), (6, 20), (7, 8), (7, 19), (7, 20), (8, 9), (8, 19), (9, 10), (9, 15), (9, 16), (9, 19), (10, 11), (10, 15), (11, 15), (11, 21), (12, 15), (12, 16), (12, 21), (13, 16), (13, 17), (13, 18), (13, 19), (13, 20), (14, 16), (14, 18), (15, 16), (15, 21), (16, 18), (16, 19), (17, 18), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [42, 43, 46], [[42, 43, 46]]⟩,
  ⟨[], 1, [37, 39], [[37, 39, 46]]⟩,
  ⟨[(1, 3)], 1, [13, 15], [[13, 15, 43]]⟩,
  ⟨[(1, 3)], 2, [14, 38], [[38, 39, 48], [14, 15, 48]]⟩,
  ⟨[], 1, [41, 49], [[38, 41, 49]]⟩,
  ⟨[(2, 5)], 2, [47, 50], [[40, 41, 50], [37, 40, 47]]⟩,
  ⟨[(2, 4), (3, 5)], 2, [12, 18], [[17, 18, 49], [12, 14, 17]]⟩,
  ⟨[(0, 5)], 1, [8, 9], [[8, 9, 42]]⟩,
  ⟨[], 1, [7, 35], [[7, 9, 35]]⟩,
  ⟨[(6, 7)], 1, [3, 4], [[3, 4, 7]]⟩,
  ⟨[], 1, [5, 36], [[4, 5, 36]]⟩,
  ⟨[(6, 8)], 2, [44, 45], [[34, 36, 45], [34, 35, 44]]⟩,
  ⟨[(6, 9)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [33], [[1, 2, 33]]⟩,
  ⟨[(6, 9)], 2, [32], [[32, 33, 45]]⟩,
  ⟨[(1, 8), (5, 9)], 2, [6, 10], [[6, 8, 11], [10, 11, 13]]⟩,
  ⟨[(1, 8), (2, 9)], 2, [27, 29], [[27, 28, 44], [28, 29, 47]]⟩,
  ⟨[(5, 9)], 2, [26, 30], [[30, 31, 32], [26, 27, 31]]⟩,
  ⟨[(3, 9)], 1, [22, 23], [[22, 23, 50]]⟩,
  ⟨[(5, 10)], 2, [21, 24], [[21, 22, 25], [24, 25, 29]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [16, 19], [[19, 20, 23], [16, 18, 20]]⟩,
  ⟨[(0, 6), (1, 7), (2, 7), (3, 7), (5, 9), (6, 10), (7, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 137438953993, 265, 153687113, 521, 17481, 33865, 4789321, 267337, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [13], [], [17], [], [], [], [9], [], [9, 10], [], [], [], [21], [], [], [1], [], [], [0, 1], [], [2], [], [], [0, 1, 2, 3, 4, 8, 9, 10, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3], [], [6], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 7, 8, 9, 10, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [17, 18], [13, 16], [], [9, 10, 19, 25, 26, 27, 28, 29], [9, 10, 19, 27, 28, 29], [0, 1, 4, 9, 10, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29], [9, 10, 19, 20, 21, 24, 25, 26, 27, 28, 29], [19], [9, 10, 27], [0, 1, 2, 3, 4, 7, 8, 9, 10, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [9, 10, 19, 27, 29], [0, 1, 4, 9, 10, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [26], [20, 21], [0, 1, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1676


open D1676
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1676
namespace Bench.D1678
namespace D1678
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 13), (1, 2), (1, 12), (1, 13), (1, 20), (2, 3), (2, 12), (2, 21), (3, 4), (3, 21), (4, 5), (4, 19), (4, 21), (5, 6), (5, 14), (5, 19), (5, 20), (6, 7), (6, 14), (7, 8), (7, 14), (7, 17), (8, 9), (8, 15), (8, 17), (9, 10), (9, 15), (9, 18), (10, 11), (10, 18), (11, 13), (11, 18), (12, 19), (12, 20), (12, 21), (13, 16), (13, 18), (13, 20), (14, 17), (14, 20), (15, 16), (15, 17), (15, 18), (16, 17), (16, 18), (16, 20), (17, 20), (19, 20), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [16, 18, 41], [[16, 18, 41]]⟩,
  ⟨[(0, 2)], 1, [15, 20], [[15, 16, 20]]⟩,
  ⟨[(0, 3)], 1, [40, 48], [[40, 41, 48]]⟩,
  ⟨[(0, 4)], 2, [19, 23], [[19, 20, 22], [22, 23, 40]]⟩,
  ⟨[], 1, [21, 26], [[21, 23, 26]]⟩,
  ⟨[], 1, [25, 43], [[25, 26, 43]]⟩,
  ⟨[(0, 5)], 2, [42, 47], [[42, 43, 45], [45, 47, 48]]⟩,
  ⟨[(5, 6)], 1, [44, 46], [[42, 44, 46]]⟩,
  ⟨[(5, 6)], 2, [38, 39], [[37, 39, 47], [37, 38, 46]]⟩,
  ⟨[(0, 6), (5, 7)], 2, [24, 29], [[24, 25, 28], [28, 29, 44]]⟩,
  ⟨[(0, 7)], 1, [32, 33], [[32, 33, 38]]⟩,
  ⟨[(7, 8)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(5, 7)], 2, [0, 6], [[0, 2, 5], [5, 6, 39]]⟩,
  ⟨[(0, 7), (5, 8)], 2, [27, 30], [[30, 31, 33], [27, 29, 31]]⟩,
  ⟨[(1, 8)], 1, [17, 49], [[17, 18, 49]]⟩,
  ⟨[(5, 8)], 2, [4, 34], [[4, 6, 35], [34, 35, 49]]⟩,
  ⟨[], 1, [36, 50], [[34, 36, 50]]⟩,
  ⟨[(5, 9)], 2, [12, 14], [[13, 14, 50], [12, 13, 17]]⟩,
  ⟨[(5, 9), (8, 10)], 2, [3, 9], [[3, 4, 8], [8, 9, 36]]⟩,
  ⟨[(8, 9)], 2, [7, 10], [[10, 11, 14], [7, 9, 11]]⟩,
  ⟨[(1, 8), (2, 9), (3, 10), (4, 5), (5, 9), (6, 10), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 4, 70793, 36213897, 137438953476, 8950921, 556307593, 9353, 65, 521],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [12], [], [], [2], [], [], [1], [], [], [0, 1], [], [], [5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [], [28], [], [25, 28], [], [], [], [24], [], [16], [], [], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [10, 11], [0, 1, 2, 3, 4, 6], [7], [2, 3], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [12, 13], [25, 26, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29], [23, 24], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 18, 22, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [12, 13, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 6, 7, 8], [0, 1, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1678


open D1678
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1678
noncomputable def D1663seed1_0 := weave 18 Bench.D1663.init Bench.D1664.init
noncomputable def D1663seed1_1 := weave 18 Bench.D1667.init Bench.D1669.init
noncomputable def D1663seed1_2 := weave 18 Bench.D1671.init Bench.D1675.init
noncomputable def D1663seed1_3 := weave 18 Bench.D1676.init Bench.D1678.init
noncomputable def D1663seed2_0 := weave 19 D1663seed1_0 D1663seed1_1
noncomputable def D1663seed2_1 := weave 19 D1663seed1_2 D1663seed1_3
noncomputable def D1663seed3_0 := weave 20 D1663seed2_0 D1663seed2_1
theorem D1663v0 : Verified Wide12x3.dims Wide12x3.wires D1663seed3_0 0 D1663seed3_0 := start _ _ _
theorem D1663ck8 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 8 D1663seed3_0 = true := by decide +kernel
theorem D1663v8 : Verified Wide12x3.dims Wide12x3.wires D1663seed3_0 8 (validMask Wide12x3.dims) := chunk_verified (n:=8) Wide12x3.good Wide12x3.perm D1663v0 D1663ck8
theorem D1663split3_0 : Full Wide12x2.dims Wide12x2.wires D1663seed2_0 8 ∧ Full Wide12x2.dims Wide12x2.wires D1663seed2_1 8 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D1663v8
theorem D1663split2_0 : Full Wide12x1.dims Wide12x1.wires D1663seed1_0 8 ∧ Full Wide12x1.dims Wide12x1.wires D1663seed1_1 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1663split3_0.1
theorem D1663split2_1 : Full Wide12x1.dims Wide12x1.wires D1663seed1_2 8 ∧ Full Wide12x1.dims Wide12x1.wires D1663seed1_3 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1663split3_0.2
theorem D1663split1_0 : Full gs net Bench.D1663.init 8 ∧ Full gs net Bench.D1664.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1663split2_0.1
theorem D1663split1_1 : Full gs net Bench.D1667.init 8 ∧ Full gs net Bench.D1669.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1663split2_0.2
theorem D1663split1_2 : Full gs net Bench.D1671.init 8 ∧ Full gs net Bench.D1675.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1663split2_1.1
theorem D1663split1_3 : Full gs net Bench.D1676.init 8 ∧ Full gs net Bench.D1678.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1663split2_1.2
theorem Bench.D1663.result : Certified Bench.D1663.D1663.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1663.program_ok routing D1663split1_0.1
#print axioms Bench.D1663.result
theorem Bench.D1664.result : Certified Bench.D1664.D1664.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1664.program_ok routing D1663split1_0.2
#print axioms Bench.D1664.result
theorem Bench.D1667.result : Certified Bench.D1667.D1667.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1667.program_ok routing D1663split1_1.1
#print axioms Bench.D1667.result
theorem Bench.D1669.result : Certified Bench.D1669.D1669.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1669.program_ok routing D1663split1_1.2
#print axioms Bench.D1669.result
theorem Bench.D1671.result : Certified Bench.D1671.D1671.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1671.program_ok routing D1663split1_2.1
#print axioms Bench.D1671.result
theorem Bench.D1675.result : Certified Bench.D1675.D1675.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1675.program_ok routing D1663split1_2.2
#print axioms Bench.D1675.result
theorem Bench.D1676.result : Certified Bench.D1676.D1676.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1676.program_ok routing D1663split1_3.1
#print axioms Bench.D1676.result
theorem Bench.D1678.result : Certified Bench.D1678.D1678.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1678.program_ok routing D1663split1_3.2
#print axioms Bench.D1678.result
