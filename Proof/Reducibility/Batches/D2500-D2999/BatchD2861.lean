import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D2861
namespace D2861
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (0, 13), (1, 2), (1, 13), (1, 14), (2, 3), (2, 14), (3, 4), (3, 14), (3, 15), (3, 16), (3, 17), (4, 5), (4, 17), (5, 6), (5, 17), (5, 18), (6, 7), (6, 18), (6, 19), (7, 8), (7, 19), (8, 9), (8, 15), (8, 19), (8, 20), (8, 21), (9, 10), (9, 21), (10, 11), (10, 12), (10, 21), (11, 12), (12, 13), (12, 20), (12, 21), (13, 14), (13, 15), (13, 20), (14, 15), (15, 16), (15, 19), (15, 20), (16, 17), (16, 18), (16, 19), (17, 18), (18, 19), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 34], [[1, 2, 34]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 34]]⟩,
  ⟨[], 1, [33, 37], [[32, 33, 37]]⟩,
  ⟨[(0, 3)], 1, [3, 35], [[2, 3, 35]]⟩,
  ⟨[(0, 3)], 2, [40, 50], [[36, 37, 50], [35, 36, 40]]⟩,
  ⟨[(3, 4)], 1, [39, 44], [[39, 40, 44]]⟩,
  ⟨[(4, 5)], 1, [38, 41], [[38, 39, 41]]⟩,
  ⟨[(0, 6)], 2, [0, 6], [[0, 3, 5], [5, 6, 38]]⟩,
  ⟨[(4, 6)], 1, [25, 27], [[25, 27, 44]]⟩,
  ⟨[(6, 7)], 1, [26, 43], [[25, 26, 43]]⟩,
  ⟨[], 1, [42, 47], [[42, 43, 47]]⟩,
  ⟨[(0, 9)], 2, [10, 12], [[11, 12, 42], [10, 11, 41]]⟩,
  ⟨[(4, 9)], 2, [4, 7], [[4, 6, 8], [7, 8, 10]]⟩,
  ⟨[(3, 8), (6, 9)], 2, [28], [[27, 28, 50]]⟩,
  ⟨[(2, 7)], 2, [24, 29], [[29, 30, 33], [24, 28, 30]]⟩,
  ⟨[(0, 8)], 1, [46, 49], [[46, 47, 49]]⟩,
  ⟨[(4, 9)], 2, [13, 48], [[45, 46, 48], [12, 13, 45]]⟩,
  ⟨[(2, 9)], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[(4, 9)], 2, [19, 20], [[19, 21, 23], [20, 21, 49]]⟩,
  ⟨[(2, 9)], 2, [16, 17], [[17, 18, 48], [16, 18, 20]]⟩,
  ⟨[(8, 9)], 2, [9, 14], [[14, 15, 17], [9, 13, 15]]⟩,
  ⟨[(0, 5), (1, 3), (2, 6), (3, 9), (4, 10), (5, 8), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 65, 2193, 4241, 8337, 279185, 2179729, 139018897, 273236625],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [20], [], [], [13], [], [13, 14], [], [], [], [], [1], [], [0, 1], [], [], [3], [], [], [4], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 17, 18], [4, 6], [], [], [], [11], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [20, 21], [13, 14, 16, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [13, 14, 16], [15], [0, 1, 2, 3, 5, 7, 8, 9, 15, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 17, 18, 19], [8], [0, 1, 2, 7, 8], [0, 1, 2, 3, 5, 7, 8, 9], [0, 1, 2], [3, 5], [12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2861


open D2861
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2861
namespace Bench.D2867
namespace D2867
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (0, 20), (1, 2), (1, 19), (2, 3), (2, 13), (2, 14), (2, 19), (3, 4), (3, 14), (4, 5), (4, 14), (4, 15), (4, 18), (5, 6), (5, 18), (6, 7), (6, 16), (6, 18), (7, 8), (7, 16), (8, 9), (8, 12), (8, 16), (9, 10), (9, 12), (9, 17), (10, 11), (10, 17), (10, 20), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 17), (13, 19), (14, 15), (15, 16), (15, 18), (16, 18), (17, 19), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 32], [[1, 3, 32]]⟩,
  ⟨[(0, 1)], 1, [2, 47], [[2, 3, 47]]⟩,
  ⟨[], 1, [45, 46], [[45, 46, 47]]⟩,
  ⟨[(0, 2)], 2, [29, 30], [[30, 31, 46], [29, 31, 32]]⟩,
  ⟨[], 1, [26, 28], [[26, 28, 30]]⟩,
  ⟨[], 1, [27, 37], [[27, 28, 37]]⟩,
  ⟨[(0, 4)], 2, [33, 40], [[39, 40, 45], [33, 37, 39]]⟩,
  ⟨[(4, 5)], 1, [34, 38], [[33, 34, 38]]⟩,
  ⟨[(5, 6)], 1, [35, 41], [[34, 35, 41]]⟩,
  ⟨[(0, 7)], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[(6, 7)], 2, [25, 42], [[24, 25, 36], [35, 36, 42]]⟩,
  ⟨[(4, 8)], 1, [7, 9], [[7, 9, 40]]⟩,
  ⟨[(1, 8)], 2, [0, 4], [[4, 5, 9], [0, 2, 5]]⟩,
  ⟨[(1, 8), (5, 9)], 2, [8], [[7, 8, 38]]⟩,
  ⟨[(4, 8)], 1, [43, 44], [[42, 43, 44]]⟩,
  ⟨[(0, 9)], 2, [13, 15], [[14, 15, 43], [13, 14, 41]]⟩,
  ⟨[(0, 9)], 1, [19, 20], [[19, 20, 44]]⟩,
  ⟨[(0, 9)], 2, [12, 16], [[16, 17, 20], [12, 15, 17]]⟩,
  ⟨[(0, 9), (7, 10)], 2, [18, 21], [[18, 19, 22], [21, 22, 25]]⟩,
  ⟨[(4, 9), (8, 10)], 2, [6, 10], [[6, 8, 11], [10, 11, 13]]⟩,
  ⟨[(0, 1), (1, 5), (2, 9), (3, 10), (4, 5), (5, 7), (6, 7), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[19207249, 145, 273, 17489, 595025, 279254097, 33873, 4, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [12], [], [], [], [11, 12], [], [0], [], [0, 1], [], [], [], [5], [], [], [4, 5], [], [2], [], [], [2, 3], [], [16], [], [], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 17], [2, 3, 4, 5, 6, 7, 9, 14, 15], [2, 3, 14], [16, 21], [10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 20, 21], [11, 12, 13], [0, 1, 8], [4, 5, 6, 7, 9], [7], [4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26], [26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2867


open D2867
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2867
namespace Bench.D2870
namespace D2870
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 12), (1, 13), (1, 18), (2, 3), (2, 13), (3, 4), (3, 13), (3, 14), (4, 5), (4, 14), (4, 15), (5, 6), (5, 15), (6, 7), (6, 15), (6, 16), (7, 8), (7, 16), (8, 9), (8, 16), (8, 17), (8, 20), (9, 10), (9, 20), (10, 11), (10, 19), (10, 20), (11, 18), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (17, 19), (17, 20), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [44, 45, 47], [[44, 45, 47]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 47]]⟩,
  ⟨[(1, 3)], 1, [24, 25], [[24, 25, 45]]⟩,
  ⟨[(1, 3)], 2, [22, 26], [[22, 25, 27], [26, 27, 30]]⟩,
  ⟨[(2, 4)], 1, [28, 32], [[28, 29, 32]]⟩,
  ⟨[(0, 4)], 2, [31, 43], [[43, 44, 46], [31, 32, 46]]⟩,
  ⟨[(1, 5)], 1, [23, 42], [[23, 24, 42]]⟩,
  ⟨[(1, 5)], 2, [36, 38], [[37, 38, 43], [36, 37, 42]]⟩,
  ⟨[(4, 6)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(4, 5)], 2, [0, 4], [[0, 2, 6], [4, 6, 38]]⟩,
  ⟨[], 1, [5, 33], [[4, 5, 33]]⟩,
  ⟨[], 1, [34, 39], [[33, 34, 39]]⟩,
  ⟨[(4, 8)], 2, [40, 41], [[35, 36, 41], [34, 35, 40]]⟩,
  ⟨[(4, 8)], 1, [10, 11], [[10, 11, 39]]⟩,
  ⟨[(7, 8)], 2, [9, 14], [[13, 14, 40], [9, 11, 13]]⟩,
  ⟨[(4, 9)], 1, [18, 19], [[18, 19, 41]]⟩,
  ⟨[(1, 9)], 2, [17, 20], [[17, 19, 21], [20, 21, 23]]⟩,
  ⟨[(1, 9), (4, 10)], 2, [12, 15], [[15, 16, 18], [12, 14, 16]]⟩,
  ⟨[(6, 9), (7, 10)], 2, [3, 7], [[3, 5, 8], [7, 8, 10]]⟩,
  ⟨[(0, 5), (1, 9), (2, 10), (3, 8), (4, 6), (5, 7), (6, 9), (7, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 33, 2185, 17033, 561801, 17994377, 4, 609391241, 34771593],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [14], [], [0], [], [0, 1], [], [], [8], [], [], [3], [], [2, 3], [], [], [4], [], [4, 5], [], [], [], [23], [], [], [23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [22], [13], [0, 1, 9, 12, 13], [0, 1, 7, 8, 9, 11, 12, 13], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19], [14, 15], [0, 1, 9], [7, 8], [2, 3, 6], [4, 5, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19], [23, 24, 25, 26, 27], [25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 23, 24, 25, 26, 27], [23, 24, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2870


open D2870
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2870
namespace Bench.D2874
namespace D2874
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (1, 2), (1, 12), (1, 13), (1, 14), (2, 3), (2, 14), (2, 15), (3, 4), (3, 15), (3, 16), (4, 5), (4, 16), (5, 6), (5, 16), (5, 17), (6, 7), (6, 17), (7, 8), (7, 17), (7, 18), (8, 9), (8, 18), (8, 19), (9, 10), (9, 19), (9, 20), (10, 11), (10, 20), (11, 12), (11, 20), (12, 13), (12, 19), (12, 20), (13, 14), (13, 18), (13, 19), (14, 15), (14, 18), (15, 16), (15, 17), (15, 18), (16, 17), (17, 18), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 37, 40], [[36, 37, 40]]⟩,
  ⟨[(1, 2)], 1, [38, 46], [[37, 38, 46]]⟩,
  ⟨[(0, 3)], 1, [5, 6], [[5, 6, 36]]⟩,
  ⟨[(2, 4)], 2, [4, 34], [[4, 5, 33], [33, 34, 38]]⟩,
  ⟨[(1, 4)], 1, [39, 43], [[39, 40, 43]]⟩,
  ⟨[], 1, [42, 45], [[42, 43, 45]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 45]]⟩,
  ⟨[(0, 6)], 2, [20, 25], [[24, 25, 46], [20, 22, 24]]⟩,
  ⟨[(1, 7)], 1, [35, 47], [[34, 35, 47]]⟩,
  ⟨[(1, 7)], 2, [23, 28], [[27, 28, 47], [23, 25, 27]]⟩,
  ⟨[(1, 8)], 1, [31, 32], [[31, 32, 35]]⟩,
  ⟨[(8, 9)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(3, 8)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(1, 7), (3, 8)], 2, [26, 29], [[29, 30, 32], [26, 28, 30]]⟩,
  ⟨[(2, 7), (4, 8)], 2, [3, 9], [[8, 9, 39], [3, 6, 8]]⟩,
  ⟨[(5, 8)], 1, [41, 44], [[41, 42, 44]]⟩,
  ⟨[(5, 9)], 2, [7, 12], [[7, 9, 11], [11, 12, 41]]⟩,
  ⟨[], 1, [10, 14], [[10, 12, 14]]⟩,
  ⟨[(5, 9)], 2, [13, 17], [[13, 14, 16], [16, 17, 44]]⟩,
  ⟨[(0, 9)], 2, [15, 18], [[15, 17, 19], [18, 19, 21]]⟩,
  ⟨[(0, 3), (1, 7), (2, 8), (3, 5), (4, 5), (5, 9), (6, 10), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 33, 65, 521, 4233, 140425, 4498569, 34907273, 278176905],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [12], [], [], [], [9], [], [], [5], [], [], [4], [], [2, 4], [], [], [0], [], [0, 1], [], [], [19], [], [], [16], [], [], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [10, 11], [12, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 20, 21, 22, 25, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 18, 19, 20, 21, 22, 25, 26, 27], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 20, 21, 22], [5, 6], [2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 20, 21], [2, 3, 4], [0, 1, 20], [18, 19], [15, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2874


open D2874
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2874
namespace Bench.D2877
namespace D2877
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (1, 2), (1, 12), (1, 13), (2, 3), (2, 13), (2, 14), (3, 4), (3, 14), (3, 15), (4, 5), (4, 15), (4, 16), (5, 6), (5, 16), (6, 7), (6, 16), (6, 17), (7, 8), (7, 17), (8, 9), (8, 17), (8, 18), (9, 10), (9, 18), (9, 19), (10, 11), (10, 19), (10, 20), (11, 12), (11, 20), (12, 13), (12, 20), (13, 14), (13, 19), (13, 20), (14, 15), (14, 19), (15, 16), (15, 18), (15, 19), (16, 17), (16, 18), (17, 18), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 37, 47], [[36, 37, 47]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 47]]⟩,
  ⟨[(1, 3)], 1, [33, 34], [[33, 34, 37]]⟩,
  ⟨[(1, 3)], 2, [28, 31], [[28, 30, 32], [31, 32, 34]]⟩,
  ⟨[(0, 4)], 1, [35, 39], [[35, 36, 39]]⟩,
  ⟨[], 1, [38, 42], [[38, 39, 42]]⟩,
  ⟨[(5, 6)], 1, [10, 11], [[10, 11, 38]]⟩,
  ⟨[(4, 7)], 2, [6, 7], [[7, 8, 35], [6, 8, 10]]⟩,
  ⟨[(1, 6)], 2, [3, 4], [[4, 5, 33], [3, 5, 7]]⟩,
  ⟨[(5, 7)], 1, [41, 46], [[41, 42, 46]]⟩,
  ⟨[(7, 8)], 1, [40, 44], [[40, 41, 44]]⟩,
  ⟨[(4, 9)], 2, [9, 14], [[13, 14, 40], [9, 11, 13]]⟩,
  ⟨[(0, 9)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(5, 8)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(7, 8)], 1, [26, 27], [[26, 27, 46]]⟩,
  ⟨[(8, 9)], 1, [22, 24], [[22, 24, 26]]⟩,
  ⟨[(4, 9)], 2, [23, 43], [[43, 44, 45], [23, 24, 45]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [25], [[25, 27, 29]]⟩,
  ⟨[(8, 9)], 1, [18, 19], [[18, 19, 43]]⟩,
  ⟨[(0, 10)], 2, [12, 15], [[15, 16, 18], [12, 14, 16]]⟩,
  ⟨[(0, 9), (2, 10)], 2, [17, 20], [[17, 19, 21], [20, 21, 23]]⟩,
  ⟨[(0, 7), (1, 6), (2, 6), (3, 5), (4, 7), (5, 6), (6, 9), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 33, 265, 2121, 16969, 561737, 17994313, 139629129, 1112707657],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [10], [], [], [17], [], [], [19], [], [], [13], [], [], [3], [], [2, 3], [], [], [0], [], [0, 1], [], [], [8], [], [], [5], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [23], [10, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27], [17, 18], [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 26, 27], [19, 20], [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 13, 14, 15, 19, 20, 21], [12, 13], [0, 1, 2, 3, 4, 6, 7, 12, 13, 14], [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 13, 14, 15], [2, 3, 4], [0, 1, 2, 3, 4, 6, 7], [0, 1, 7], [8, 9], [5, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2877


open D2877
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2877
namespace Bench.D2882
namespace D2882
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 13), (1, 14), (1, 18), (2, 3), (2, 14), (2, 17), (3, 4), (3, 17), (3, 19), (4, 5), (4, 19), (5, 6), (5, 15), (5, 19), (6, 7), (6, 12), (6, 15), (7, 8), (7, 12), (8, 9), (8, 12), (8, 16), (9, 10), (9, 16), (9, 20), (10, 11), (10, 20), (11, 18), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (13, 14), (13, 16), (13, 18), (14, 15), (14, 17), (15, 17), (15, 19), (16, 18), (16, 20), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 5, 37], [[4, 5, 37]]⟩,
  ⟨[(0, 2)], 1, [6, 39], [[4, 6, 39]]⟩,
  ⟨[(0, 3)], 1, [33, 34], [[33, 34, 37]]⟩,
  ⟨[(0, 4)], 2, [36, 44], [[33, 36, 38], [38, 39, 44]]⟩,
  ⟨[(2, 4)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(2, 4)], 2, [32, 45], [[31, 32, 47], [44, 45, 47]]⟩,
  ⟨[(0, 5)], 1, [35, 40], [[34, 35, 40]]⟩,
  ⟨[], 1, [41, 42], [[40, 41, 42]]⟩,
  ⟨[(1, 7)], 2, [3, 9], [[3, 5, 8], [8, 9, 41]]⟩,
  ⟨[(0, 7)], 1, [27, 28], [[27, 28, 45]]⟩,
  ⟨[(3, 8)], 2, [23, 24], [[23, 25, 27], [24, 25, 36]]⟩,
  ⟨[(3, 7), (4, 8)], 2, [26, 29], [[26, 28, 30], [29, 30, 32]]⟩,
  ⟨[(4, 8)], 1, [21, 22], [[21, 22, 24]]⟩,
  ⟨[(5, 8)], 2, [18, 20], [[18, 19, 22], [19, 20, 35]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 20]]⟩,
  ⟨[(1, 9)], 2, [17, 46], [[42, 43, 46], [16, 17, 43]]⟩,
  ⟨[(0, 9)], 2, [7, 12], [[11, 12, 46], [7, 9, 11]]⟩,
  ⟨[(0, 9)], 2, [10, 13], [[13, 14, 17], [10, 12, 14]]⟩,
  ⟨[(0, 2), (1, 6), (3, 9), (4, 10), (5, 6), (6, 8), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[566409, 17, 33, 74889, 35955849, 521, 4, 4233, 279225481],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [22], [], [15], [], [], [3], [], [], [1], [], [], [0, 1], [], [], [6], [], [7], [], [7, 9], [], [], [12], [], [], [10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27], [10, 11], [0, 1, 2, 3, 4, 5, 6, 8, 15, 16, 17, 18, 25, 27], [0, 1, 2, 3, 4, 5, 6, 8, 15, 16, 17, 18], [6, 8], [7, 9, 13], [27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 23, 25, 27], [22, 26], [0, 1, 2, 3, 4, 5, 15, 16, 17], [15, 16], [0, 1, 2, 3, 4, 5], [0, 1, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27], [12, 14], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2882


open D2882
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2882
namespace Bench.D2885
namespace D2885
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 12), (1, 17), (1, 18), (2, 3), (2, 17), (3, 4), (3, 17), (3, 19), (4, 5), (4, 19), (5, 6), (5, 16), (5, 19), (6, 7), (6, 15), (6, 16), (7, 8), (7, 15), (8, 9), (8, 14), (8, 15), (9, 10), (9, 13), (9, 14), (9, 20), (10, 11), (10, 20), (11, 18), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 18), (13, 20), (14, 15), (15, 16), (16, 17), (16, 19), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 35, 42], [[34, 35, 42]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 42]]⟩,
  ⟨[(2, 3)], 1, [22, 27], [[22, 23, 27]]⟩,
  ⟨[(0, 3)], 2, [26, 33], [[33, 34, 39], [26, 27, 39]]⟩,
  ⟨[], 1, [38, 40], [[33, 38, 40]]⟩,
  ⟨[(4, 5)], 1, [4, 6], [[4, 6, 38]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(4, 6)], 2, [32, 41], [[40, 41, 47], [31, 32, 47]]⟩,
  ⟨[(1, 7)], 1, [36, 43], [[35, 36, 43]]⟩,
  ⟨[(5, 8)], 2, [5, 44], [[4, 5, 37], [36, 37, 44]]⟩,
  ⟨[(1, 7), (3, 8)], 2, [28], [[26, 28, 41]]⟩,
  ⟨[], 2, [25, 29], [[29, 30, 32], [25, 28, 30]]⟩,
  ⟨[(3, 7)], 1, [45, 46], [[44, 45, 46]]⟩,
  ⟨[(7, 8)], 1, [15, 16], [[15, 16, 45]]⟩,
  ⟨[(5, 9)], 2, [14, 18], [[18, 19, 43], [14, 15, 19]]⟩,
  ⟨[(2, 8)], 2, [17, 20], [[17, 18, 21], [20, 21, 24]]⟩,
  ⟨[(7, 9)], 1, [10, 11], [[10, 11, 46]]⟩,
  ⟨[(1, 10)], 2, [3, 7], [[3, 5, 8], [7, 8, 10]]⟩,
  ⟨[(1, 9), (5, 10)], 2, [9, 12], [[9, 11, 13], [12, 13, 16]]⟩,
  ⟨[(0, 4), (2, 5), (3, 9), (4, 10), (6, 8), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 72503945, 9589385, 283273, 37513, 33, 4, 2185, 273830537],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [20], [], [2], [], [2, 3], [], [], [0], [], [], [0, 1], [], [], [8], [], [5], [], [], [5, 6], [], [], [25], [], [], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 26, 27], [0, 1, 2, 3, 4, 7, 8, 9, 10, 14, 15, 16], [0, 1, 2, 3, 4, 9, 10, 14, 15], [14], [20, 21], [24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27], [13], [5, 6, 26], [7, 8], [0, 1, 2, 3, 4, 9, 10], [0, 1, 9], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2885


open D2885
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2885
namespace Bench.D2896
namespace D2896
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 12), (0, 13), (0, 17), (1, 2), (1, 13), (1, 18), (2, 3), (2, 18), (3, 4), (3, 14), (3, 18), (4, 5), (4, 12), (4, 14), (4, 15), (5, 6), (5, 15), (5, 19), (6, 7), (6, 19), (6, 21), (7, 8), (7, 21), (8, 9), (8, 20), (8, 21), (9, 10), (9, 20), (10, 11), (10, 17), (10, 20), (11, 17), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 18), (14, 18), (15, 16), (15, 19), (16, 17), (16, 19), (16, 20), (16, 21), (17, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 37, 42], [[36, 37, 42]]⟩,
  ⟨[(0, 2)], 1, [14, 16], [[14, 16, 36]]⟩,
  ⟨[], 1, [13, 18], [[13, 16, 18]]⟩,
  ⟨[(0, 3)], 2, [19, 45], [[18, 19, 43], [42, 43, 45]]⟩,
  ⟨[(2, 4)], 1, [15, 35], [[14, 15, 35]]⟩,
  ⟨[], 1, [34, 39], [[34, 35, 39]]⟩,
  ⟨[(4, 6)], 1, [10, 11], [[10, 11, 15]]⟩,
  ⟨[(4, 6)], 2, [12, 40], [[39, 40, 41], [11, 12, 41]]⟩,
  ⟨[(1, 7)], 1, [38, 44], [[37, 38, 44]]⟩,
  ⟨[(5, 8)], 2, [3, 4], [[2, 4, 38], [2, 3, 34]]⟩,
  ⟨[(1, 8)], 2, [0, 7], [[0, 3, 6], [6, 7, 40]]⟩,
  ⟨[(6, 7)], 2, [5, 8], [[8, 9, 12], [5, 7, 9]]⟩,
  ⟨[(2, 8)], 1, [47, 49], [[45, 47, 49]]⟩,
  ⟨[(5, 9)], 2, [48, 50], [[46, 47, 50], [44, 46, 48]]⟩,
  ⟨[(3, 8), (5, 9)], 2, [17, 22], [[21, 22, 49], [17, 19, 21]]⟩,
  ⟨[(1, 9)], 1, [33], [[1, 4, 33]]⟩,
  ⟨[(3, 8)], 2, [30, 32], [[31, 32, 48], [30, 31, 33]]⟩,
  ⟨[(1, 9)], 1, [20, 24], [[20, 22, 24]]⟩,
  ⟨[(5, 9)], 2, [23, 26], [[23, 24, 27], [26, 27, 50]]⟩,
  ⟨[(1, 9)], 2, [25, 28], [[25, 26, 29], [28, 29, 32]]⟩,
  ⟨[(0, 6), (1, 7), (3, 4), (4, 6), (5, 6), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 2337, 66849, 137438953476, 16, 129, 533793, 76686625, 4334881],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [15], [], [], [14], [], [], [13, 14], [], [13, 14, 15, 16, 18, 20, 21, 22, 23, 24], [22], [], [], [27], [], [], [9], [], [], [4], [], [], [2, 4], [], [0], [], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [18], [13, 14, 15, 16, 18, 20, 21, 23], [13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 28], [], [17], [13, 14, 15, 16, 20, 21], [15, 16], [13, 14, 21], [13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 28, 29], [25, 27], [17, 19], [13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3, 4, 8, 9, 10, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [8, 9, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [8, 9], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2896


open D2896
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2896
noncomputable def D2861seed1_0 := weave 18 Bench.D2861.init Bench.D2867.init
noncomputable def D2861seed1_1 := weave 18 Bench.D2870.init Bench.D2874.init
noncomputable def D2861seed1_2 := weave 18 Bench.D2877.init Bench.D2882.init
noncomputable def D2861seed1_3 := weave 18 Bench.D2885.init Bench.D2896.init
noncomputable def D2861seed2_0 := weave 19 D2861seed1_0 D2861seed1_1
noncomputable def D2861seed2_1 := weave 19 D2861seed1_2 D2861seed1_3
noncomputable def D2861seed3_0 := weave 20 D2861seed2_0 D2861seed2_1
theorem D2861v0 : Verified Wide12x3.dims Wide12x3.wires D2861seed3_0 0 D2861seed3_0 := start _ _ _
theorem D2861ck7 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 7 D2861seed3_0 = true := by decide +kernel
theorem D2861v7 : Verified Wide12x3.dims Wide12x3.wires D2861seed3_0 7 (validMask Wide12x3.dims) := chunk_verified (n:=7) Wide12x3.good Wide12x3.perm D2861v0 D2861ck7
theorem D2861split3_0 : Full Wide12x2.dims Wide12x2.wires D2861seed2_0 7 ∧ Full Wide12x2.dims Wide12x2.wires D2861seed2_1 7 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D2861v7
theorem D2861split2_0 : Full Wide12x1.dims Wide12x1.wires D2861seed1_0 7 ∧ Full Wide12x1.dims Wide12x1.wires D2861seed1_1 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2861split3_0.1
theorem D2861split2_1 : Full Wide12x1.dims Wide12x1.wires D2861seed1_2 7 ∧ Full Wide12x1.dims Wide12x1.wires D2861seed1_3 7 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2861split3_0.2
theorem D2861split1_0 : Full gs net Bench.D2861.init 7 ∧ Full gs net Bench.D2867.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2861split2_0.1
theorem D2861split1_1 : Full gs net Bench.D2870.init 7 ∧ Full gs net Bench.D2874.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2861split2_0.2
theorem D2861split1_2 : Full gs net Bench.D2877.init 7 ∧ Full gs net Bench.D2882.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2861split2_1.1
theorem D2861split1_3 : Full gs net Bench.D2885.init 7 ∧ Full gs net Bench.D2896.init 7 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2861split2_1.2
theorem Bench.D2861.result : Certified Bench.D2861.D2861.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2861.program_ok routing D2861split1_0.1
#print axioms Bench.D2861.result
theorem Bench.D2867.result : Certified Bench.D2867.D2867.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2867.program_ok routing D2861split1_0.2
#print axioms Bench.D2867.result
theorem Bench.D2870.result : Certified Bench.D2870.D2870.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2870.program_ok routing D2861split1_1.1
#print axioms Bench.D2870.result
theorem Bench.D2874.result : Certified Bench.D2874.D2874.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2874.program_ok routing D2861split1_1.2
#print axioms Bench.D2874.result
theorem Bench.D2877.result : Certified Bench.D2877.D2877.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2877.program_ok routing D2861split1_2.1
#print axioms Bench.D2877.result
theorem Bench.D2882.result : Certified Bench.D2882.D2882.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2882.program_ok routing D2861split1_2.2
#print axioms Bench.D2882.result
theorem Bench.D2885.result : Certified Bench.D2885.D2885.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2885.program_ok routing D2861split1_3.1
#print axioms Bench.D2885.result
theorem Bench.D2896.result : Certified Bench.D2896.D2896.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2896.program_ok routing D2861split1_3.2
#print axioms Bench.D2896.result
