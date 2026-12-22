import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D1799
namespace D1799
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 15), (1, 19), (2, 3), (2, 12), (2, 15), (3, 4), (3, 12), (3, 14), (4, 5), (4, 14), (5, 6), (5, 13), (5, 14), (6, 7), (6, 13), (7, 8), (7, 13), (7, 18), (8, 9), (8, 16), (8, 18), (9, 10), (9, 16), (10, 11), (10, 16), (10, 17), (11, 17), (11, 19), (12, 14), (12, 15), (12, 17), (13, 14), (13, 18), (14, 17), (14, 18), (15, 17), (15, 19), (16, 17), (16, 18), (17, 18), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [10, 11, 32], [[10, 11, 32]]⟩,
  ⟨[], 1, [34, 37], [[32, 34, 37]]⟩,
  ⟨[(2, 3)], 1, [33, 39], [[33, 34, 39]]⟩,
  ⟨[(0, 4)], 2, [6, 8], [[7, 8, 33], [6, 7, 10]]⟩,
  ⟨[(2, 4)], 1, [38, 43], [[37, 38, 43]]⟩,
  ⟨[], 1, [41, 42], [[41, 42, 43]]⟩,
  ⟨[(5, 6)], 1, [28, 29], [[28, 29, 41]]⟩,
  ⟨[(6, 7)], 1, [25, 26], [[25, 26, 28]]⟩,
  ⟨[(5, 7)], 2, [22, 24], [[22, 23, 26], [23, 24, 42]]⟩,
  ⟨[(2, 8)], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[(0, 8)], 2, [5, 44], [[4, 5, 40], [39, 40, 44]]⟩,
  ⟨[(8, 9)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(8, 9)], 2, [30], [[30, 31, 44]]⟩,
  ⟨[(6, 8)], 2, [27], [[27, 29, 30]]⟩,
  ⟨[(2, 8)], 1, [19, 21], [[19, 21, 24]]⟩,
  ⟨[(4, 8)], 2, [20, 35], [[20, 21, 36], [35, 36, 38]]⟩,
  ⟨[(8, 9)], 1, [17, 18], [[17, 18, 20]]⟩,
  ⟨[(8, 9)], 2, [14, 16], [[14, 15, 18], [15, 16, 35]]⟩,
  ⟨[(1, 9)], 2, [9, 12], [[9, 11, 13], [12, 13, 16]]⟩,
  ⟨[(0, 6), (1, 6), (2, 3), (3, 9), (4, 10), (5, 6), (6, 8), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 37449, 2121, 17, 9065033, 575296073, 2249289, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [11], [], [], [14], [], [22], [], [], [0], [], [], [0, 1], [], [2], [], [2, 4], [], [], [], [7], [], [15], [], [15, 17], [], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [22, 25], [14, 21], [0, 1, 2, 3, 4, 5, 6, 7, 15, 16, 17, 18, 19, 20, 22, 24, 25], [0, 1, 3], [2, 4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 15, 16, 17, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [11, 12], [15, 17, 18], [7, 16], [7, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1799


open D1799
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1799
namespace Bench.D1820
namespace D1820
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 17), (1, 19), (2, 3), (2, 17), (3, 4), (3, 15), (3, 17), (4, 5), (4, 13), (4, 15), (5, 6), (5, 13), (5, 18), (6, 7), (6, 18), (6, 20), (7, 8), (7, 20), (8, 9), (8, 12), (8, 14), (8, 20), (9, 10), (9, 12), (10, 11), (10, 12), (10, 16), (11, 16), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 15), (13, 18), (14, 18), (14, 20), (15, 17), (16, 17), (16, 19), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [15, 16, 40], [[15, 16, 40]]⟩,
  ⟨[], 1, [38, 41], [[38, 40, 41]]⟩,
  ⟨[(2, 3)], 1, [33, 34], [[33, 34, 38]]⟩,
  ⟨[(0, 4)], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(3, 4)], 2, [13, 35], [[12, 13, 39], [33, 35, 39]]⟩,
  ⟨[], 1, [37, 43], [[35, 37, 43]]⟩,
  ⟨[(4, 5)], 2, [8, 10], [[9, 10, 43], [8, 9, 13]]⟩,
  ⟨[(2, 6)], 1, [42, 47], [[41, 42, 47]]⟩,
  ⟨[(0, 7)], 2, [23, 25], [[23, 24, 34], [24, 25, 42]]⟩,
  ⟨[(0, 6), (1, 7)], 2, [14, 19], [[18, 19, 47], [14, 16, 18]]⟩,
  ⟨[(1, 6)], 2, [17, 20], [[17, 19, 21], [20, 21, 25]]⟩,
  ⟨[(4, 7)], 1, [36, 44], [[36, 37, 44]]⟩,
  ⟨[(7, 8)], 1, [29, 30], [[29, 30, 36]]⟩,
  ⟨[(0, 9)], 2, [22, 26], [[22, 23, 27], [26, 27, 29]]⟩,
  ⟨[(7, 9)], 1, [45, 46], [[44, 45, 46]]⟩,
  ⟨[(0, 10)], 2, [28, 32], [[31, 32, 45], [28, 30, 31]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(0, 9)], 2, [0, 4], [[0, 2, 5], [4, 5, 46]]⟩,
  ⟨[(2, 9)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(0, 2), (1, 9), (2, 10), (3, 5), (4, 5), (5, 9), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9587017, 4425, 17975625, 585, 1146243401, 17, 67913, 4, 543049],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [2], [], [1], [], [], [0, 1], [], [], [20], [], [24], [], [], [15], [], [], [12], [], [], [], [12, 13], [], [8], [], [8, 9], [], [6], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [12, 13, 14, 15, 16, 17, 18, 24, 25, 26, 27], [16], [12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27], [8, 9, 10], [0, 1, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [12, 13, 14, 15, 17, 18, 24, 26, 27], [20, 22], [24, 27], [12, 13, 14, 15, 17, 18], [12, 13, 17], [0, 1, 19], [0, 1, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3], [14, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1820


open D1820
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1820
namespace Bench.D1860
namespace D1860
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 15), (1, 2), (1, 15), (1, 18), (2, 3), (2, 18), (2, 20), (3, 4), (3, 20), (4, 5), (4, 16), (4, 17), (4, 20), (5, 6), (5, 12), (5, 17), (6, 7), (6, 12), (7, 8), (7, 12), (7, 13), (8, 9), (8, 13), (9, 10), (9, 13), (9, 14), (10, 11), (10, 14), (11, 14), (11, 15), (12, 13), (12, 17), (12, 19), (13, 14), (13, 18), (13, 19), (14, 15), (14, 18), (15, 18), (16, 17), (16, 18), (16, 19), (16, 20), (17, 19), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [32, 34, 37], [[32, 34, 37]]⟩,
  ⟨[], 1, [36, 46], [[36, 37, 46]]⟩,
  ⟨[(1, 3)], 1, [33, 45], [[33, 34, 45]]⟩,
  ⟨[(1, 3)], 2, [41, 42], [[41, 43, 45], [42, 43, 46]]⟩,
  ⟨[(3, 4)], 1, [12, 13], [[12, 13, 41]]⟩,
  ⟨[(1, 4)], 2, [11, 16], [[11, 13, 17], [16, 17, 33]]⟩,
  ⟨[(1, 4), (3, 5)], 2, [14, 47], [[12, 14, 44], [42, 44, 47]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 47]]⟩,
  ⟨[(4, 5)], 2, [6, 9], [[6, 8, 10], [9, 10, 14]]⟩,
  ⟨[(2, 6)], 1, [35, 39], [[35, 36, 39]]⟩,
  ⟨[], 1, [38, 40], [[38, 39, 40]]⟩,
  ⟨[(4, 7)], 2, [3, 4], [[3, 5, 7], [4, 5, 40]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 4]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(4, 8)], 2, [30], [[30, 31, 38]]⟩,
  ⟨[(6, 8)], 1, [26, 27], [[26, 27, 35]]⟩,
  ⟨[(6, 8)], 2, [25, 28], [[25, 27, 29], [28, 29, 30]]⟩,
  ⟨[(0, 9)], 1, [21, 22], [[21, 22, 32]]⟩,
  ⟨[(3, 10)], 2, [15, 18], [[15, 16, 19], [18, 19, 21]]⟩,
  ⟨[(3, 9), (6, 10)], 2, [20, 23], [[20, 22, 24], [23, 24, 26]]⟩,
  ⟨[(0, 4), (1, 7), (2, 5), (3, 5), (4, 7), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[68169, 4491849, 143952457, 4, 4681, 8777, 33, 17179937353, 265],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [10], [], [], [11], [], [], [15], [], [], [], [15, 16], [], [], [20], [], [2], [], [2, 3], [], [], [0], [], [0, 1], [], [], [5], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4], [20, 21], [], [0, 1, 7], [2, 3, 4, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4, 27], [0, 1, 2, 3, 4, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 7, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [10, 12], [22], [11, 15, 16, 17, 18, 19], [20, 21, 22, 23, 25], [15, 16, 18], [20, 21, 25], [11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [11, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1860


open D1860
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1860
namespace Bench.D1863
namespace D1863
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 15), (1, 17), (1, 20), (2, 3), (2, 15), (3, 4), (3, 15), (3, 16), (4, 5), (4, 16), (5, 6), (5, 16), (5, 18), (6, 7), (6, 18), (6, 19), (7, 8), (7, 12), (7, 19), (8, 9), (8, 12), (9, 10), (9, 12), (9, 14), (10, 11), (10, 14), (11, 14), (11, 20), (12, 13), (12, 14), (12, 15), (12, 17), (12, 19), (13, 15), (13, 16), (13, 18), (13, 19), (14, 17), (14, 20), (15, 16), (15, 17), (16, 18), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 35, 41], [[33, 35, 41]]⟩,
  ⟨[(1, 2)], 1, [34, 44], [[34, 35, 44]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 44]]⟩,
  ⟨[(1, 3)], 2, [6, 42], [[41, 42, 46], [5, 6, 46]]⟩,
  ⟨[(3, 4)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(3, 4)], 2, [30], [[30, 31, 42]]⟩,
  ⟨[(1, 4)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[], 1, [7, 10], [[7, 8, 10]]⟩,
  ⟨[(2, 6)], 1, [32, 37], [[32, 34, 37]]⟩,
  ⟨[(2, 6)], 2, [11, 38], [[10, 11, 43], [37, 38, 43]]⟩,
  ⟨[], 1, [39, 45], [[38, 39, 45]]⟩,
  ⟨[(2, 8)], 2, [36, 47], [[39, 40, 47], [32, 36, 40]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 47]]⟩,
  ⟨[(2, 9)], 2, [14, 15], [[15, 16, 45], [14, 16, 18]]⟩,
  ⟨[(2, 8), (7, 9)], 2, [17, 21], [[21, 22, 36], [17, 19, 22]]⟩,
  ⟨[(6, 8), (7, 9)], 2, [9, 12], [[12, 13, 15], [9, 11, 13]]⟩,
  ⟨[(0, 9)], 1, [26, 27], [[26, 27, 33]]⟩,
  ⟨[(7, 10)], 2, [20, 23], [[20, 21, 24], [23, 24, 26]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [25, 28], [[28, 29, 30], [25, 27, 29]]⟩,
  ⟨[(0, 3), (1, 4), (2, 5), (3, 8), (4, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2249353, 4297216649, 143807113, 17, 2185, 33, 70281, 545417, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [22], [], [19], [], [18, 19], [], [], [6], [], [5, 6], [], [], [10], [], [], [], [8], [], [2], [], [2, 3], [], [], [1], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27], [], [2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 25, 26], [7, 8], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [7, 8, 10, 11, 12, 13], [7, 8, 13], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 25, 26, 27], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27], [15, 18, 19], [25], [5, 6, 9], [22, 24], [10, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1863


open D1863
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1863
namespace Bench.D2272
namespace D2272
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 17), (2, 19), (3, 4), (3, 17), (4, 5), (4, 14), (4, 17), (5, 6), (5, 14), (6, 7), (6, 13), (6, 14), (7, 8), (7, 13), (8, 9), (8, 13), (8, 15), (8, 16), (9, 10), (9, 16), (9, 18), (10, 11), (10, 18), (11, 18), (11, 20), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 15), (14, 15), (14, 17), (15, 16), (16, 18), (17, 18), (17, 19), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [43, 44, 45], [[43, 44, 45]]⟩,
  ⟨[(1, 2)], 1, [7, 8], [[7, 8, 44]]⟩,
  ⟨[], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[(1, 3)], 2, [5, 46], [[4, 5, 47], [45, 46, 47]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 46]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(3, 4)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(0, 4)], 1, [35, 36], [[35, 36, 43]]⟩,
  ⟨[], 1, [34, 42], [[34, 36, 42]]⟩,
  ⟨[(5, 6)], 1, [33, 41], [[33, 34, 41]]⟩,
  ⟨[(4, 7)], 2, [39, 40], [[32, 35, 40], [32, 33, 39]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 40]]⟩,
  ⟨[(2, 7)], 2, [6, 9], [[6, 7, 10], [9, 10, 13]]⟩,
  ⟨[(5, 8)], 1, [26, 27], [[26, 27, 42]]⟩,
  ⟨[(3, 8)], 2, [25, 28], [[28, 29, 30], [25, 27, 29]]⟩,
  ⟨[(3, 8), (4, 9)], 2, [21, 23], [[23, 24, 41], [21, 24, 26]]⟩,
  ⟨[(6, 8)], 2, [22, 37], [[22, 23, 38], [37, 38, 39]]⟩,
  ⟨[(2, 9)], 1, [11, 15], [[11, 12, 15]]⟩,
  ⟨[(2, 9)], 2, [14, 17], [[14, 15, 18], [17, 18, 37]]⟩,
  ⟨[(8, 9)], 2, [16, 19], [[16, 17, 20], [19, 20, 22]]⟩,
  ⟨[(2, 7), (3, 5), (4, 7), (5, 8), (6, 9), (7, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4294971977, 150089, 4681, 8997449, 17386057, 137, 136923721, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [20], [], [], [25], [], [12], [], [], [12, 13], [], [4], [], [], [2, 4], [], [0], [], [0, 1], [], [], [], [8], [], [], [10], [9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27], [], [0, 1, 2, 3, 4, 5, 6, 16], [0, 1, 2, 3, 4, 5, 6, 7, 16, 17], [12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 16, 17, 18], [2, 3, 4], [0, 1, 5], [0, 1, 2, 3, 4, 5, 6], [12, 13, 14], [7], [8, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19], [25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27], [20, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2272


open D2272
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2272
namespace Bench.D2593
namespace D2593
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 17), (1, 20), (2, 3), (2, 16), (2, 17), (3, 4), (3, 15), (3, 16), (4, 5), (4, 15), (4, 18), (5, 6), (5, 18), (6, 7), (6, 12), (6, 18), (7, 8), (7, 12), (8, 9), (8, 12), (8, 19), (9, 10), (9, 14), (9, 19), (10, 11), (10, 14), (11, 14), (11, 20), (12, 18), (12, 19), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (14, 17), (14, 18), (14, 19), (14, 20), (15, 16), (15, 18), (16, 17), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [7, 8, 45], [[7, 8, 45]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 45]]⟩,
  ⟨[(1, 3)], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[], 1, [5, 46], [[4, 5, 46]]⟩,
  ⟨[(1, 4)], 2, [34, 42], [[34, 37, 39], [39, 42, 46]]⟩,
  ⟨[(2, 5)], 1, [35, 43], [[35, 36, 43]]⟩,
  ⟨[(4, 6)], 2, [40, 44], [[35, 38, 44], [34, 38, 40]]⟩,
  ⟨[(2, 6)], 1, [30, 31], [[30, 31, 42]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(1, 6)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(0, 5), (4, 6)], 2, [6, 10], [[10, 11, 43], [6, 7, 11]]⟩,
  ⟨[(0, 6)], 1, [41, 47], [[40, 41, 47]]⟩,
  ⟨[(6, 7)], 1, [26, 27], [[26, 27, 41]]⟩,
  ⟨[(1, 8)], 2, [25, 28], [[25, 26, 29], [28, 29, 30]]⟩,
  ⟨[(0, 7), (2, 8)], 2, [9, 14], [[13, 14, 44], [9, 10, 13]]⟩,
  ⟨[(1, 8)], 1, [22, 24], [[22, 24, 27]]⟩,
  ⟨[(6, 8)], 2, [23, 32], [[23, 24, 33], [32, 33, 47]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 32]]⟩,
  ⟨[(1, 9)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(1, 9), (8, 10)], 2, [17, 20], [[17, 18, 21], [20, 21, 23]]⟩,
  ⟨[(0, 4), (1, 3), (2, 5), (3, 7), (4, 7), (5, 8), (6, 9), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[299593, 17252389449, 72520265, 1097, 137, 17, 16969, 17994313, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [16], [], [], [25], [], [], [15], [], [9], [], [], [2], [], [], [2, 3], [], [0], [], [0, 1], [], [], [], [7], [], [10], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4], [0, 1, 5], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 19, 20, 21, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 19, 20, 21, 22, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13], [7, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27], [14, 15], [8, 9], [25, 27], [16, 24], [0, 1, 2, 3, 4, 5, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2593


open D2593
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2593
namespace Bench.D2631
namespace D2631
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 13), (2, 17), (2, 18), (3, 4), (3, 17), (4, 5), (4, 16), (4, 17), (5, 6), (5, 15), (5, 16), (6, 7), (6, 14), (6, 15), (7, 8), (7, 12), (7, 14), (8, 9), (8, 12), (9, 10), (9, 12), (9, 13), (9, 19), (10, 11), (10, 19), (11, 19), (11, 20), (12, 13), (12, 14), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (13, 19), (14, 15), (15, 16), (16, 17), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 33], [[1, 2, 33]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 46], [[4, 5, 46]]⟩,
  ⟨[(0, 2)], 2, [32, 45], [[45, 46, 47], [32, 33, 47]]⟩,
  ⟨[(0, 3)], 1, [3, 9], [[3, 4, 9]]⟩,
  ⟨[(0, 3)], 2, [7, 41], [[7, 9, 40], [40, 41, 45]]⟩,
  ⟨[(3, 4)], 1, [8, 39], [[7, 8, 39]]⟩,
  ⟨[(4, 5)], 1, [6, 11], [[6, 8, 11]]⟩,
  ⟨[], 1, [10, 14], [[10, 11, 14]]⟩,
  ⟨[(4, 6)], 2, [13, 38], [[13, 14, 44], [38, 39, 44]]⟩,
  ⟨[(6, 7)], 1, [12, 17], [[12, 13, 17]]⟩,
  ⟨[(6, 7)], 2, [16, 37], [[37, 38, 43], [16, 17, 43]]⟩,
  ⟨[(7, 8)], 1, [15, 20], [[15, 16, 20]]⟩,
  ⟨[(7, 8)], 2, [19, 36], [[19, 20, 42], [36, 37, 42]]⟩,
  ⟨[(8, 9)], 1, [18, 23], [[18, 19, 23]]⟩,
  ⟨[(8, 9)], 2, [22, 34], [[22, 23, 35], [34, 35, 36]]⟩,
  ⟨[(3, 9)], 2, [27, 29], [[28, 29, 41], [27, 28, 34]]⟩,
  ⟨[(3, 10)], 2, [21, 24], [[24, 25, 27], [21, 22, 25]]⟩,
  ⟨[(2, 9), (3, 10)], 2, [26, 30], [[26, 29, 31], [30, 31, 32]]⟩,
  ⟨[(0, 1), (2, 5), (3, 4), (4, 6), (5, 7), (6, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4494409, 137, 562249, 70729, 9289, 265, 17, 556045385, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [26], [], [], [], [22], [], [18], [], [], [17, 18], [], [], [14], [], [], [11], [], [], [8], [], [3], [], [2, 3], [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [], [], [0], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [6, 8], [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [12, 13, 14, 15, 16, 17, 18, 19], [15, 16, 17, 18, 19], [19], [20, 22], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [9, 11], [13, 14], [15, 17, 18], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [25, 26], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2631


open D2631
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2631
namespace Bench.D2637
namespace D2637
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 12), (1, 19), (2, 3), (2, 12), (2, 13), (3, 4), (3, 13), (4, 5), (4, 13), (4, 18), (5, 6), (5, 18), (6, 7), (6, 17), (6, 18), (7, 8), (7, 17), (8, 9), (8, 16), (8, 17), (9, 10), (9, 14), (9, 16), (10, 11), (10, 14), (10, 15), (11, 15), (11, 19), (12, 13), (12, 15), (12, 18), (12, 19), (13, 18), (14, 15), (14, 16), (14, 18), (15, 18), (15, 19), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 41], [[30, 31, 41]]⟩,
  ⟨[(0, 2)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 2, [4, 33], [[33, 35, 41], [4, 5, 35]]⟩,
  ⟨[(2, 3)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[], 1, [8, 32], [[7, 8, 32]]⟩,
  ⟨[(2, 4)], 2, [36, 40], [[32, 34, 36], [33, 34, 40]]⟩,
  ⟨[(2, 5)], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[(4, 5)], 2, [9, 13], [[12, 13, 36], [9, 10, 12]]⟩,
  ⟨[(2, 6)], 1, [37, 39], [[37, 39, 40]]⟩,
  ⟨[(1, 7)], 2, [27, 28], [[27, 29, 30], [28, 29, 37]]⟩,
  ⟨[(1, 7)], 1, [38, 43], [[38, 39, 43]]⟩,
  ⟨[(1, 8)], 2, [24, 26], [[25, 26, 38], [24, 25, 28]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 26]]⟩,
  ⟨[(1, 8)], 2, [23, 44], [[42, 43, 44], [22, 23, 42]]⟩,
  ⟨[(8, 9)], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[(8, 9)], 2, [16, 18], [[16, 17, 20], [17, 18, 44]]⟩,
  ⟨[(2, 9)], 2, [11, 14], [[14, 15, 18], [11, 13, 15]]⟩,
  ⟨[(1, 3), (2, 4), (3, 5), (4, 9), (5, 10), (6, 9), (7, 8), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 265, 36260425, 556354121, 4803145, 150089, 8777, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [23], [], [20], [], [], [16], [], [15, 16], [], [], [1], [], [], [0, 1], [], [2], [], [], [2, 4], [], [], [7], [], [9], [], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20], [14, 15, 16, 17, 19, 20], [22, 23], [14, 15, 16], [9, 12], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [2, 4, 6], [0, 1, 2, 3, 4, 5, 6], [0, 1, 3]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2637


open D2637
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2637
noncomputable def D1799seed1_0 := weave 18 Bench.D1799.init Bench.D1820.init
noncomputable def D1799seed1_1 := weave 18 Bench.D1860.init Bench.D1863.init
noncomputable def D1799seed1_2 := weave 18 Bench.D2272.init Bench.D2593.init
noncomputable def D1799seed1_3 := weave 18 Bench.D2631.init Bench.D2637.init
noncomputable def D1799seed2_0 := weave 19 D1799seed1_0 D1799seed1_1
noncomputable def D1799seed2_1 := weave 19 D1799seed1_2 D1799seed1_3
noncomputable def D1799seed3_0 := weave 20 D1799seed2_0 D1799seed2_1
theorem D1799v0 : Verified Wide12x3.dims Wide12x3.wires D1799seed3_0 0 D1799seed3_0 := start _ _ _
theorem D1799ck10 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 10 D1799seed3_0 = true := by decide +kernel
theorem D1799v10 : Verified Wide12x3.dims Wide12x3.wires D1799seed3_0 10 (validMask Wide12x3.dims) := chunk_verified (n:=10) Wide12x3.good Wide12x3.perm D1799v0 D1799ck10
theorem D1799split3_0 : Full Wide12x2.dims Wide12x2.wires D1799seed2_0 10 ∧ Full Wide12x2.dims Wide12x2.wires D1799seed2_1 10 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D1799v10
theorem D1799split2_0 : Full Wide12x1.dims Wide12x1.wires D1799seed1_0 10 ∧ Full Wide12x1.dims Wide12x1.wires D1799seed1_1 10 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1799split3_0.1
theorem D1799split2_1 : Full Wide12x1.dims Wide12x1.wires D1799seed1_2 10 ∧ Full Wide12x1.dims Wide12x1.wires D1799seed1_3 10 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D1799split3_0.2
theorem D1799split1_0 : Full gs net Bench.D1799.init 10 ∧ Full gs net Bench.D1820.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1799split2_0.1
theorem D1799split1_1 : Full gs net Bench.D1860.init 10 ∧ Full gs net Bench.D1863.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1799split2_0.2
theorem D1799split1_2 : Full gs net Bench.D2272.init 10 ∧ Full gs net Bench.D2593.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1799split2_1.1
theorem D1799split1_3 : Full gs net Bench.D2631.init 10 ∧ Full gs net Bench.D2637.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D1799split2_1.2
theorem Bench.D1799.result : Certified Bench.D1799.D1799.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1799.program_ok routing D1799split1_0.1
#print axioms Bench.D1799.result
theorem Bench.D1820.result : Certified Bench.D1820.D1820.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1820.program_ok routing D1799split1_0.2
#print axioms Bench.D1820.result
theorem Bench.D1860.result : Certified Bench.D1860.D1860.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1860.program_ok routing D1799split1_1.1
#print axioms Bench.D1860.result
theorem Bench.D1863.result : Certified Bench.D1863.D1863.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1863.program_ok routing D1799split1_1.2
#print axioms Bench.D1863.result
theorem Bench.D2272.result : Certified Bench.D2272.D2272.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2272.program_ok routing D1799split1_2.1
#print axioms Bench.D2272.result
theorem Bench.D2593.result : Certified Bench.D2593.D2593.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2593.program_ok routing D1799split1_2.2
#print axioms Bench.D2593.result
theorem Bench.D2631.result : Certified Bench.D2631.D2631.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2631.program_ok routing D1799split1_3.1
#print axioms Bench.D2631.result
theorem Bench.D2637.result : Certified Bench.D2637.D2637.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2637.program_ok routing D1799split1_3.2
#print axioms Bench.D2637.result
