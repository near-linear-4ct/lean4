import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D2643
namespace D2643
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 17), (1, 20), (2, 3), (2, 13), (2, 17), (3, 4), (3, 13), (4, 5), (4, 12), (4, 13), (5, 6), (5, 12), (6, 7), (6, 12), (6, 14), (7, 8), (7, 14), (7, 16), (8, 9), (8, 16), (8, 19), (9, 10), (9, 19), (10, 11), (10, 15), (10, 18), (10, 19), (11, 18), (11, 20), (12, 13), (12, 14), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (14, 16), (15, 16), (15, 18), (15, 19), (16, 19), (17, 18), (17, 20), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[], 1, [31, 47], [[31, 32, 47]]⟩,
  ⟨[], 1, [45, 46], [[45, 46, 47]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 46], [0, 2, 5]]⟩,
  ⟨[(1, 3)], 1, [27, 29], [[27, 29, 31]]⟩,
  ⟨[], 1, [28, 42], [[28, 29, 42]]⟩,
  ⟨[(4, 5)], 1, [30, 43], [[28, 30, 43]]⟩,
  ⟨[], 1, [41, 44], [[41, 43, 44]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 44]]⟩,
  ⟨[(5, 7)], 2, [22, 25], [[22, 24, 26], [25, 26, 30]]⟩,
  ⟨[(0, 7), (4, 8)], 2, [36, 38], [[36, 39, 42], [38, 39, 45]]⟩,
  ⟨[(6, 8)], 2, [37], [[36, 37, 41]]⟩,
  ⟨[(5, 7)], 1, [19, 21], [[19, 21, 23]]⟩,
  ⟨[(5, 7)], 2, [20, 35], [[20, 21, 40], [35, 37, 40]]⟩,
  ⟨[(1, 7), (6, 8)], 2, [3, 7], [[7, 8, 38], [3, 4, 8]]⟩,
  ⟨[(1, 8)], 1, [16, 18], [[16, 18, 20]]⟩,
  ⟨[(6, 8)], 2, [17, 33], [[17, 18, 34], [33, 34, 35]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 33]]⟩,
  ⟨[(8, 10)], 2, [11, 14], [[11, 12, 15], [14, 15, 17]]⟩,
  ⟨[(1, 9), (8, 10)], 2, [6, 9], [[6, 7, 10], [9, 10, 13]]⟩,
  ⟨[(0, 2), (1, 7), (2, 9), (3, 10), (4, 7), (5, 8), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 137, 281161, 306793033, 2181705, 17, 575228489, 17386057, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [24], [], [], [9], [], [0], [], [], [0, 1], [], [2], [], [2, 3], [], [], [7], [], [], [12], [], [], [16], [], [], [], [16, 17], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 4], [2, 3, 5], [0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 16, 17, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21], [7, 10], [12, 16, 17, 18, 19, 20], [21], [16, 17, 20], [12, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2643


open D2643
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2643
namespace Bench.D2645
namespace D2645
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 16), (2, 19), (3, 4), (3, 15), (3, 16), (4, 5), (4, 15), (5, 6), (5, 14), (5, 15), (6, 7), (6, 13), (6, 14), (7, 8), (7, 13), (8, 9), (8, 12), (8, 13), (9, 10), (9, 12), (9, 18), (10, 11), (10, 17), (10, 18), (11, 17), (11, 20), (12, 13), (12, 16), (12, 18), (13, 14), (13, 16), (14, 15), (14, 16), (15, 16), (16, 17), (16, 18), (16, 19), (17, 18), (17, 19), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 4, 8], [[3, 4, 8]]⟩,
  ⟨[(1, 2)], 1, [5, 47], [[4, 5, 47]]⟩,
  ⟨[], 1, [45, 46], [[45, 46, 47]]⟩,
  ⟨[(1, 4)], 2, [7, 41], [[7, 8, 43], [41, 43, 45]]⟩,
  ⟨[(2, 4)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(1, 4)], 2, [31], [[31, 32, 46]]⟩,
  ⟨[(2, 4)], 1, [42, 44], [[41, 42, 44]]⟩,
  ⟨[(4, 5)], 1, [34, 35], [[34, 35, 42]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 35]]⟩,
  ⟨[(5, 7)], 1, [33, 37], [[33, 34, 37]]⟩,
  ⟨[(6, 8)], 2, [22, 24], [[23, 24, 33], [22, 23, 26]]⟩,
  ⟨[(2, 7), (4, 8)], 2, [28, 30], [[28, 29, 31], [29, 30, 44]]⟩,
  ⟨[(5, 7)], 2, [25], [[25, 27, 30]]⟩,
  ⟨[(4, 7)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 21]]⟩,
  ⟨[(6, 8)], 2, [19, 39], [[36, 37, 39], [18, 19, 36]]⟩,
  ⟨[(8, 9)], 1, [14, 15], [[14, 15, 19]]⟩,
  ⟨[(8, 9)], 2, [16, 40], [[38, 39, 40], [15, 16, 38]]⟩,
  ⟨[(3, 9)], 2, [6, 10], [[10, 11, 40], [6, 7, 11]]⟩,
  ⟨[(3, 9)], 2, [9, 12], [[12, 13, 16], [9, 10, 13]]⟩,
  ⟨[(0, 1), (2, 3), (3, 9), (4, 10), (5, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9589321, 283209, 37449, 1097, 137, 575820361, 139612745, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [22], [], [], [27], [], [], [3], [], [1], [], [], [0, 1], [], [], [6], [], [9], [], [], [9, 10], [], [15], [], [], [], [11], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27], [9, 10, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 16], [15, 17], [6, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8], [0, 1, 5], [0, 1, 2, 3, 4, 5], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18], [23, 27], [11, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 23, 24, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27], [22, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2645


open D2645
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2645
namespace Bench.D2650
namespace D2650
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 12), (1, 18), (2, 3), (2, 12), (3, 4), (3, 12), (3, 13), (4, 5), (4, 13), (5, 6), (5, 13), (5, 19), (6, 7), (6, 19), (7, 8), (7, 16), (7, 19), (8, 9), (8, 16), (8, 17), (9, 10), (9, 14), (9, 17), (10, 11), (10, 14), (10, 20), (11, 18), (11, 20), (12, 13), (12, 15), (12, 18), (13, 14), (13, 15), (13, 16), (13, 17), (13, 19), (14, 15), (14, 17), (14, 20), (15, 18), (15, 20), (16, 17), (16, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 43], [[33, 34, 43]]⟩,
  ⟨[], 1, [44, 47], [[43, 44, 47]]⟩,
  ⟨[(0, 3)], 1, [32, 36], [[32, 33, 36]]⟩,
  ⟨[(2, 3)], 2, [35, 42], [[35, 36, 40], [40, 42, 44]]⟩,
  ⟨[], 1, [28, 29], [[28, 29, 42]]⟩,
  ⟨[(4, 5)], 1, [24, 25], [[24, 25, 28]]⟩,
  ⟨[(3, 5)], 2, [26, 38], [[35, 38, 41], [25, 26, 41]]⟩,
  ⟨[(0, 5), (4, 6)], 2, [27, 30], [[27, 29, 31], [30, 31, 47]]⟩,
  ⟨[(0, 6)], 1, [21, 23], [[21, 23, 26]]⟩,
  ⟨[(4, 6)], 2, [22, 37], [[22, 23, 45], [37, 38, 45]]⟩,
  ⟨[], 1, [39, 46], [[37, 39, 46]]⟩,
  ⟨[(6, 7)], 2, [18, 20], [[18, 19, 22], [19, 20, 46]]⟩,
  ⟨[(0, 8)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(1, 7)], 2, [0, 4], [[4, 5, 34], [0, 2, 5]]⟩,
  ⟨[(0, 8)], 1, [16, 17], [[16, 17, 20]]⟩,
  ⟨[(6, 8)], 2, [13, 14], [[14, 15, 39], [13, 15, 17]]⟩,
  ⟨[(0, 9)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(2, 9)], 2, [6, 10], [[6, 7, 9], [9, 10, 32]]⟩,
  ⟨[(0, 9)], 2, [8, 11], [[8, 10, 12], [11, 12, 14]]⟩,
  ⟨[(0, 7), (1, 2), (2, 7), (3, 9), (4, 10), (5, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 1097, 35989833, 8589934609, 600393, 8726857, 4, 35145, 556083529],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [9], [], [4], [], [2, 4], [], [], [0], [], [0, 1], [], [], [6], [], [], [6, 7], [], [11], [], [], [], [16], [], [21], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [17], [2, 3, 4], [], [8, 9], [0, 1, 5, 6, 7, 11, 12, 13, 14, 15, 16, 19, 20], [2, 3, 4, 25], [0, 1, 5, 6, 7, 12, 13], [0, 1, 5, 6, 7, 11, 12, 13, 14, 15], [0, 1, 5], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 19, 20, 23, 25], [16, 20], [21, 22], [8, 9, 27], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25], [11, 14], [6, 7, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2650


open D2650
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2650
namespace Bench.D2665
namespace D2665
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 21), (1, 2), (1, 19), (1, 21), (2, 3), (2, 13), (2, 19), (3, 4), (3, 13), (4, 5), (4, 12), (4, 13), (5, 6), (5, 12), (6, 7), (6, 12), (6, 15), (7, 8), (7, 15), (7, 18), (8, 9), (8, 18), (8, 20), (9, 10), (9, 17), (9, 20), (10, 11), (10, 16), (10, 17), (11, 16), (11, 21), (12, 13), (12, 15), (13, 14), (13, 15), (13, 16), (13, 17), (13, 19), (14, 15), (14, 17), (14, 18), (14, 20), (15, 18), (16, 17), (16, 19), (16, 21), (17, 20), (18, 20), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 50], [[4, 5, 50]]⟩,
  ⟨[(0, 2)], 2, [31, 46], [[46, 47, 50], [31, 32, 47]]⟩,
  ⟨[(2, 3)], 1, [28, 29], [[28, 29, 31]]⟩,
  ⟨[], 1, [30, 45], [[29, 30, 45]]⟩,
  ⟨[], 1, [37, 38], [[37, 38, 45]]⟩,
  ⟨[], 1, [35, 41], [[35, 38, 41]]⟩,
  ⟨[(6, 7)], 1, [36, 40], [[35, 36, 40]]⟩,
  ⟨[(6, 8)], 1, [43, 48], [[41, 43, 48]]⟩,
  ⟨[(6, 9)], 2, [44, 49], [[42, 43, 49], [40, 42, 44]]⟩,
  ⟨[(6, 9)], 1, [26, 27], [[26, 27, 48]]⟩,
  ⟨[(6, 9)], 2, [22, 23], [[22, 24, 27], [23, 24, 49]]⟩,
  ⟨[(4, 9), (6, 10)], 2, [25], [[25, 26, 30]]⟩,
  ⟨[(2, 8), (5, 9)], 2, [39], [[37, 39, 46]]⟩,
  ⟨[(0, 7)], 2, [3, 7], [[7, 8, 39], [3, 4, 8]]⟩,
  ⟨[(2, 7), (6, 8)], 2, [19, 20], [[19, 21, 23], [20, 21, 44]]⟩,
  ⟨[], 1, [16, 18], [[16, 18, 20]]⟩,
  ⟨[(0, 8)], 2, [17, 33], [[17, 18, 34], [33, 34, 36]]⟩,
  ⟨[(6, 9)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(6, 9)], 2, [9, 12], [[12, 13, 33], [9, 10, 13]]⟩,
  ⟨[(8, 9)], 2, [11, 14], [[14, 15, 17], [11, 12, 15]]⟩,
  ⟨[(0, 1), (1, 2), (2, 6), (3, 8), (4, 9), (5, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 137, 34359738505, 281161, 575228489, 71912009, 2181705, 17, 17386057, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [28], [], [], [11], [], [4], [], [], [3, 4], [], [1], [], [0, 1], [], [], [7], [], [], [8], [], [], [], [14], [], [], [13], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [2, 3, 4], [0, 1, 5], [], [0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 16, 17, 18, 19, 20, 21], [10, 11], [0, 1, 2, 3, 4, 5, 6, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 16, 17, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 9, 18, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 17, 18, 20], [7, 9], [13, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28], [14, 16], [8, 15], [27, 28]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2665


open D2665
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2665
namespace Bench.D2666
namespace D2666
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 17), (1, 20), (2, 3), (2, 20), (2, 21), (3, 4), (3, 14), (3, 21), (4, 5), (4, 14), (4, 15), (5, 6), (5, 15), (5, 18), (6, 7), (6, 18), (6, 19), (7, 8), (7, 19), (8, 9), (8, 12), (8, 19), (9, 10), (9, 12), (9, 13), (10, 11), (10, 13), (11, 13), (11, 17), (12, 13), (12, 18), (12, 19), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (14, 15), (14, 16), (14, 21), (15, 18), (16, 17), (16, 20), (16, 21), (17, 20), (18, 19), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [7, 8, 50], [[7, 8, 50]]⟩,
  ⟨[], 1, [46, 47], [[46, 47, 50]]⟩,
  ⟨[(0, 3)], 1, [3, 5], [[3, 5, 7]]⟩,
  ⟨[(2, 3)], 2, [4, 45], [[4, 5, 48], [45, 46, 48]]⟩,
  ⟨[(3, 4)], 1, [0, 2], [[0, 2, 4]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(3, 4)], 2, [31, 38], [[38, 39, 45], [31, 32, 39]]⟩,
  ⟨[(0, 4)], 2, [36, 43], [[42, 43, 47], [36, 38, 42]]⟩,
  ⟨[(1, 4)], 2, [6, 10], [[10, 11, 43], [6, 8, 11]]⟩,
  ⟨[(1, 5)], 1, [37, 41], [[36, 37, 41]]⟩,
  ⟨[(1, 5)], 2, [9, 14], [[13, 14, 41], [9, 10, 13]]⟩,
  ⟨[(1, 6)], 1, [40, 44], [[37, 40, 44]]⟩,
  ⟨[(1, 6)], 2, [12, 17], [[16, 17, 44], [12, 14, 16]]⟩,
  ⟨[(1, 7)], 1, [33, 34], [[33, 34, 40]]⟩,
  ⟨[(7, 8)], 1, [27, 28], [[27, 28, 33]]⟩,
  ⟨[(8, 9)], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[(7, 9)], 2, [25, 49], [[34, 35, 49], [24, 25, 35]]⟩,
  ⟨[(1, 9)], 2, [15, 20], [[19, 20, 49], [15, 17, 19]]⟩,
  ⟨[(1, 9)], 2, [18, 21], [[18, 20, 22], [21, 22, 25]]⟩,
  ⟨[(0, 9), (8, 10)], 2, [26, 29], [[29, 30, 31], [26, 28, 30]]⟩,
  ⟨[(0, 3), (1, 2), (2, 4), (3, 5), (4, 6), (5, 6), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[19173961, 279220809, 1097, 16969, 275157127753, 4, 135753, 1086025, 33, 265],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [24], [], [], [27], [], [], [], [18], [], [15], [], [], [12], [], [], [5], [], [], [2], [], [], [2, 3], [], [8], [], [], [1], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29], [8, 9], [2, 3, 4, 5, 6, 7], [2, 3, 7], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29], [2, 3, 4, 5, 6, 7, 8, 9, 10], [14, 15], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20], [17, 18], [11, 12], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 25, 26, 27, 28, 29], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 27, 28, 29], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [24, 25], [4, 5], [27, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2666


open D2666
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2666
namespace Bench.D2690
namespace D2690
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 13), (1, 20), (2, 3), (2, 13), (2, 18), (2, 19), (3, 4), (3, 12), (3, 19), (4, 5), (4, 12), (4, 14), (5, 6), (5, 14), (5, 15), (6, 7), (6, 15), (7, 8), (7, 15), (7, 16), (8, 9), (8, 16), (9, 10), (9, 16), (9, 17), (10, 11), (10, 17), (11, 17), (11, 20), (12, 14), (12, 16), (12, 19), (13, 17), (13, 18), (13, 20), (14, 15), (14, 16), (15, 16), (16, 17), (16, 18), (16, 19), (17, 18), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 38], [[4, 5, 38]]⟩,
  ⟨[(0, 2)], 2, [31, 36], [[36, 38, 46], [31, 32, 46]]⟩,
  ⟨[], 1, [37, 45], [[36, 37, 45]]⟩,
  ⟨[(3, 4)], 1, [7, 8], [[7, 8, 37]]⟩,
  ⟨[], 1, [9, 47], [[8, 9, 47]]⟩,
  ⟨[], 1, [43, 44], [[43, 44, 47]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 44]]⟩,
  ⟨[(7, 8)], 1, [33, 40], [[33, 34, 40]]⟩,
  ⟨[(7, 9)], 1, [11, 12], [[11, 12, 35]]⟩,
  ⟨[(8, 10)], 2, [10, 15], [[10, 11, 14], [14, 15, 33]]⟩,
  ⟨[(0, 9), (4, 10)], 2, [3], [[3, 4, 7]]⟩,
  ⟨[(5, 9)], 2, [6], [[6, 9, 12]]⟩,
  ⟨[(3, 7), (6, 8)], 2, [42], [[42, 43, 45]]⟩,
  ⟨[(4, 7)], 1, [13, 17], [[13, 15, 17]]⟩,
  ⟨[(3, 7)], 2, [18, 41], [[17, 18, 39], [39, 40, 41]]⟩,
  ⟨[(2, 8)], 1, [29, 30], [[29, 30, 31]]⟩,
  ⟨[(4, 8)], 2, [26, 27], [[27, 28, 42], [26, 28, 30]]⟩,
  ⟨[(2, 9)], 1, [22, 23], [[22, 23, 41]]⟩,
  ⟨[(7, 10)], 2, [16, 19], [[16, 18, 20], [19, 20, 22]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [21, 24], [[21, 23, 25], [24, 25, 27]]⟩,
  ⟨[(0, 1), (1, 5), (2, 6), (3, 5), (4, 5), (5, 6), (6, 7), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2121, 17, 33865, 271433, 8987721, 287908937, 265, 521, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [26], [], [13], [], [], [], [], [12], [], [14], [], [], [10], [], [], [2], [], [2, 3], [], [], [0], [], [0, 1], [], [], [6], [6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [14, 15], [2, 3, 4, 8, 9, 10, 14, 15, 17], [12, 16], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [13, 21], [25, 26], [8, 10], [2, 3, 4, 8, 9, 10], [2, 3, 4], [0, 1, 5], [2, 3, 4, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20], [2, 3, 4, 8, 9, 10, 12, 14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26], [20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2690


open D2690
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2690
namespace Bench.D2796
namespace D2796
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 16), (1, 17), (1, 20), (2, 3), (2, 17), (3, 4), (3, 15), (3, 17), (4, 5), (4, 14), (4, 15), (5, 6), (5, 13), (5, 14), (6, 7), (6, 13), (7, 8), (7, 12), (7, 13), (7, 16), (8, 9), (8, 12), (9, 10), (9, 12), (9, 19), (10, 11), (10, 18), (10, 19), (11, 18), (11, 20), (12, 16), (12, 19), (13, 14), (13, 16), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17), (16, 18), (16, 19), (16, 20), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [20, 21, 25], [[20, 21, 25]]⟩,
  ⟨[(1, 2)], 1, [23, 34], [[21, 23, 34]]⟩,
  ⟨[], 1, [35, 44], [[34, 35, 44]]⟩,
  ⟨[(1, 4)], 2, [24, 28], [[27, 28, 35], [24, 25, 27]]⟩,
  ⟨[], 1, [26, 31], [[26, 28, 31]]⟩,
  ⟨[(1, 4)], 2, [30, 43], [[30, 31, 46], [43, 44, 46]]⟩,
  ⟨[(4, 5)], 1, [29, 32], [[29, 30, 32]]⟩,
  ⟨[(4, 5)], 2, [33, 45], [[32, 33, 47], [43, 45, 47]]⟩,
  ⟨[(5, 6)], 1, [2], [[1, 2, 33]]⟩,
  ⟨[], 2, [0, 4], [[4, 6, 45], [0, 2, 6]]⟩,
  ⟨[(2, 6)], 1, [22, 37], [[22, 23, 37]]⟩,
  ⟨[], 1, [36, 39], [[36, 37, 39]]⟩,
  ⟨[(7, 8)], 1, [16, 17], [[16, 17, 36]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 17]]⟩,
  ⟨[(7, 9)], 2, [14, 40], [[38, 39, 40], [13, 14, 38]]⟩,
  ⟨[(2, 9)], 2, [5, 41], [[4, 5, 42], [40, 41, 42]]⟩,
  ⟨[(2, 9)], 2, [9, 11], [[10, 11, 41], [9, 10, 14]]⟩,
  ⟨[(6, 9), (8, 10)], 2, [15, 18], [[18, 19, 22], [15, 16, 19]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [3, 7], [[3, 5, 8], [7, 8, 11]]⟩,
  ⟨[(0, 5), (1, 9), (2, 10), (3, 6), (4, 7), (5, 10), (6, 8), (7, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2396809, 70281, 8841, 1161, 17, 33, 1158976137, 286560905, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [15], [], [0], [], [], [0, 1], [], [], [5], [], [], [10], [], [3], [], [], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [], [27], [], [24, 27], [], [], [], [22], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 26], [23, 24, 27], [10, 11], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12], [5, 9], [0, 1, 4, 5, 6, 7, 8, 9], [0, 1, 4, 6, 7], [0, 1, 4], [6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 23, 24, 25, 26, 27], [14, 15], [20, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2796


open D2796
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2796
namespace Bench.D2799
namespace D2799
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 14), (2, 19), (3, 4), (3, 14), (4, 5), (4, 13), (4, 14), (5, 6), (5, 13), (6, 7), (6, 12), (6, 13), (7, 8), (7, 12), (7, 16), (8, 9), (8, 15), (8, 16), (9, 10), (9, 15), (9, 18), (10, 11), (10, 17), (10, 18), (11, 17), (11, 20), (12, 13), (12, 14), (12, 16), (13, 14), (14, 15), (14, 16), (14, 17), (14, 18), (14, 19), (15, 16), (15, 18), (17, 18), (17, 19), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[], 1, [31, 46], [[31, 32, 46]]⟩,
  ⟨[], 1, [45, 47], [[45, 46, 47]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 47], [0, 2, 5]]⟩,
  ⟨[], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(0, 3)], 2, [7, 39], [[7, 8, 41], [39, 41, 45]]⟩,
  ⟨[], 1, [40, 44], [[39, 40, 44]]⟩,
  ⟨[(1, 4)], 2, [28, 30], [[28, 29, 31], [29, 30, 44]]⟩,
  ⟨[(1, 5)], 1, [37, 43], [[37, 40, 43]]⟩,
  ⟨[(5, 6)], 1, [38, 42], [[37, 38, 42]]⟩,
  ⟨[(6, 7)], 1, [34, 35], [[34, 35, 38]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 35]]⟩,
  ⟨[(6, 8)], 2, [19, 23], [[23, 24, 42], [19, 21, 24]]⟩,
  ⟨[(5, 8)], 2, [22, 27], [[26, 27, 43], [22, 23, 26]]⟩,
  ⟨[(1, 8)], 2, [25], [[25, 27, 30]]⟩,
  ⟨[(7, 8)], 1, [33, 36], [[33, 34, 36]]⟩,
  ⟨[(6, 9)], 2, [16, 18], [[16, 17, 20], [17, 18, 33]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 18]]⟩,
  ⟨[(6, 9)], 2, [11, 13], [[12, 13, 36], [11, 12, 15]]⟩,
  ⟨[(3, 9)], 2, [6, 9], [[9, 10, 13], [6, 7, 10]]⟩,
  ⟨[(0, 2), (1, 2), (2, 9), (3, 10), (4, 10), (5, 6), (6, 8), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[150089, 4681, 137, 8997449, 2181705, 575228489, 139020873, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [24], [], [], [22], [], [1], [], [], [0, 1], [], [3], [], [], [3, 4], [], [5], [], [], [], [12], [], [10], [], [], [], [8], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [3, 4, 6], [0, 1, 2, 3, 4, 6, 7], [5, 13], [0, 1, 2], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16], [20, 22], [11, 12], [9, 10], [8, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25], [23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2799


open D2799
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2799
noncomputable def D2643seed1_0 := weave 18 Bench.D2643.init Bench.D2645.init
noncomputable def D2643seed1_1 := weave 18 Bench.D2650.init Bench.D2665.init
noncomputable def D2643seed1_2 := weave 18 Bench.D2666.init Bench.D2690.init
noncomputable def D2643seed1_3 := weave 18 Bench.D2796.init Bench.D2799.init
noncomputable def D2643seed2_0 := weave 19 D2643seed1_0 D2643seed1_1
noncomputable def D2643seed2_1 := weave 19 D2643seed1_2 D2643seed1_3
noncomputable def D2643seed3_0 := weave 20 D2643seed2_0 D2643seed2_1
theorem D2643v0 : Verified Wide12x3.dims Wide12x3.wires D2643seed3_0 0 D2643seed3_0 := start _ _ _
theorem D2643ck8 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 8 D2643seed3_0 = true := by decide +kernel
theorem D2643v8 : Verified Wide12x3.dims Wide12x3.wires D2643seed3_0 8 (validMask Wide12x3.dims) := chunk_verified (n:=8) Wide12x3.good Wide12x3.perm D2643v0 D2643ck8
theorem D2643split3_0 : Full Wide12x2.dims Wide12x2.wires D2643seed2_0 8 ∧ Full Wide12x2.dims Wide12x2.wires D2643seed2_1 8 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D2643v8
theorem D2643split2_0 : Full Wide12x1.dims Wide12x1.wires D2643seed1_0 8 ∧ Full Wide12x1.dims Wide12x1.wires D2643seed1_1 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2643split3_0.1
theorem D2643split2_1 : Full Wide12x1.dims Wide12x1.wires D2643seed1_2 8 ∧ Full Wide12x1.dims Wide12x1.wires D2643seed1_3 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2643split3_0.2
theorem D2643split1_0 : Full gs net Bench.D2643.init 8 ∧ Full gs net Bench.D2645.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2643split2_0.1
theorem D2643split1_1 : Full gs net Bench.D2650.init 8 ∧ Full gs net Bench.D2665.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2643split2_0.2
theorem D2643split1_2 : Full gs net Bench.D2666.init 8 ∧ Full gs net Bench.D2690.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2643split2_1.1
theorem D2643split1_3 : Full gs net Bench.D2796.init 8 ∧ Full gs net Bench.D2799.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2643split2_1.2
theorem Bench.D2643.result : Certified Bench.D2643.D2643.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2643.program_ok routing D2643split1_0.1
#print axioms Bench.D2643.result
theorem Bench.D2645.result : Certified Bench.D2645.D2645.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2645.program_ok routing D2643split1_0.2
#print axioms Bench.D2645.result
theorem Bench.D2650.result : Certified Bench.D2650.D2650.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2650.program_ok routing D2643split1_1.1
#print axioms Bench.D2650.result
theorem Bench.D2665.result : Certified Bench.D2665.D2665.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2665.program_ok routing D2643split1_1.2
#print axioms Bench.D2665.result
theorem Bench.D2666.result : Certified Bench.D2666.D2666.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2666.program_ok routing D2643split1_2.1
#print axioms Bench.D2666.result
theorem Bench.D2690.result : Certified Bench.D2690.D2690.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2690.program_ok routing D2643split1_2.2
#print axioms Bench.D2690.result
theorem Bench.D2796.result : Certified Bench.D2796.D2796.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2796.program_ok routing D2643split1_3.1
#print axioms Bench.D2796.result
theorem Bench.D2799.result : Certified Bench.D2799.D2799.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2799.program_ok routing D2643split1_3.2
#print axioms Bench.D2799.result
