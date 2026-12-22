import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D2875
namespace D2875
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 13), (1, 2), (1, 13), (2, 3), (2, 13), (2, 14), (3, 4), (3, 14), (3, 15), (3, 16), (4, 5), (4, 16), (5, 6), (5, 16), (5, 17), (6, 7), (6, 17), (7, 8), (7, 17), (7, 18), (8, 9), (8, 18), (9, 10), (9, 18), (9, 19), (9, 20), (10, 11), (10, 20), (11, 12), (11, 20), (12, 13), (12, 19), (12, 20), (13, 14), (13, 19), (14, 15), (14, 19), (15, 16), (15, 17), (15, 18), (15, 19), (16, 17), (17, 18), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [32, 35], [[31, 32, 35]]⟩,
  ⟨[], 1, [34, 47], [[34, 35, 47]]⟩,
  ⟨[(0, 3)], 2, [3, 37], [[33, 34, 37], [2, 3, 33]]⟩,
  ⟨[(0, 3)], 1, [27, 28], [[27, 28, 47]]⟩,
  ⟨[(1, 3)], 2, [25, 29], [[25, 28, 30], [29, 30, 32]]⟩,
  ⟨[(1, 4)], 1, [26, 46], [[26, 27, 46]]⟩,
  ⟨[], 1, [42, 43], [[42, 43, 46]]⟩,
  ⟨[(0, 5)], 2, [36, 38], [[38, 39, 43], [36, 37, 39]]⟩,
  ⟨[(2, 6)], 1, [0, 5], [[0, 3, 5]]⟩,
  ⟨[(5, 6)], 2, [4, 8], [[7, 8, 36], [4, 5, 7]]⟩,
  ⟨[(2, 6)], 2, [6, 11], [[10, 11, 38], [6, 8, 10]]⟩,
  ⟨[(0, 7)], 1, [41, 45], [[41, 42, 45]]⟩,
  ⟨[(0, 8)], 2, [12, 44], [[11, 12, 40], [40, 41, 44]]⟩,
  ⟨[(0, 8)], 1, [21, 22], [[21, 22, 45]]⟩,
  ⟨[(4, 8)], 2, [20, 23], [[23, 24, 26], [20, 22, 24]]⟩,
  ⟨[(0, 9)], 1, [16, 17], [[16, 17, 44]]⟩,
  ⟨[(4, 9)], 2, [15, 18], [[15, 17, 19], [18, 19, 21]]⟩,
  ⟨[(4, 9), (7, 10)], 2, [9, 13], [[13, 14, 16], [9, 12, 14]]⟩,
  ⟨[(0, 5), (1, 2), (2, 6), (3, 9), (4, 10), (5, 10), (6, 7), (7, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 273, 2129, 4177, 139857, 4498001, 143958609, 278176337],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [15], [], [14, 15], [], [], [12], [], [], [], [1], [], [0, 1], [], [], [2], [], [2, 3], [], [], [6], [], [5, 6], [], [], [], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [20, 21], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25], [13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 18, 19], [8], [0, 1, 4, 8, 9], [0, 1, 2, 3, 4, 7, 8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18, 19], [0, 1, 4], [2, 3, 7], [5, 6, 19], [22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2875


open D2875
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2875
namespace Bench.D2880
namespace D2880
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (1, 2), (1, 12), (1, 13), (2, 3), (2, 13), (2, 14), (3, 4), (3, 14), (3, 15), (4, 5), (4, 15), (4, 16), (5, 6), (5, 16), (6, 7), (6, 16), (6, 17), (7, 8), (7, 17), (8, 9), (8, 17), (8, 18), (8, 19), (9, 10), (9, 19), (10, 11), (10, 19), (10, 20), (11, 12), (11, 20), (12, 13), (12, 20), (13, 14), (13, 19), (13, 20), (14, 15), (14, 18), (14, 19), (15, 16), (15, 18), (16, 17), (16, 18), (17, 18), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [31, 32, 34], [[31, 32, 34]]⟩,
  ⟨[(1, 2)], 1, [28, 30], [[28, 30, 32]]⟩,
  ⟨[(1, 3)], 1, [33, 37], [[33, 34, 37]]⟩,
  ⟨[(1, 3)], 2, [29, 36], [[36, 37, 47], [29, 30, 47]]⟩,
  ⟨[(0, 4)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(1, 3)], 2, [0, 5], [[4, 5, 33], [0, 2, 4]]⟩,
  ⟨[], 1, [3, 7], [[3, 5, 7]]⟩,
  ⟨[(0, 4)], 2, [8, 40], [[7, 8, 35], [35, 36, 40]]⟩,
  ⟨[(4, 5)], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[(4, 6)], 1, [39, 46], [[39, 40, 46]]⟩,
  ⟨[(4, 7)], 2, [11, 42], [[38, 39, 42], [10, 11, 38]]⟩,
  ⟨[(6, 7)], 1, [9, 13], [[9, 11, 13]]⟩,
  ⟨[(6, 7)], 2, [14, 44], [[41, 42, 44], [13, 14, 41]]⟩,
  ⟨[(1, 8)], 1, [26, 27], [[26, 27, 29]]⟩,
  ⟨[(4, 8)], 2, [22, 24], [[22, 25, 27], [24, 25, 46]]⟩,
  ⟨[(1, 8)], 2, [23, 43], [[43, 44, 45], [23, 24, 45]]⟩,
  ⟨[(8, 9)], 1, [20, 21], [[20, 21, 23]]⟩,
  ⟨[(8, 9)], 2, [17, 18], [[17, 19, 21], [18, 19, 43]]⟩,
  ⟨[(7, 9)], 2, [12, 15], [[15, 16, 18], [12, 14, 16]]⟩,
  ⟨[(0, 3), (1, 3), (2, 5), (3, 6), (4, 9), (5, 10), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 33, 265, 2121, 16969, 561737, 17994313, 34771529, 1146262089],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [21], [], [], [19], [], [], [16], [], [], [12], [], [], [1], [], [0, 1], [], [], [2], [], [2, 4], [], [], [], [7], [], [7, 9], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27], [26], [20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25], [17, 19], [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24], [14, 16], [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 16], [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16], [11, 12], [0, 1, 2, 3, 4, 5, 6, 10, 11, 12], [0, 1, 3], [0, 1, 2, 3, 4, 5, 6], [2, 4, 6], [8], [7, 9, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2880


open D2880
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2880
namespace Bench.D2881
namespace D2881
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 12), (2, 16), (3, 4), (3, 12), (4, 5), (4, 12), (4, 13), (4, 19), (5, 6), (5, 19), (6, 7), (6, 17), (6, 19), (7, 8), (7, 17), (8, 9), (8, 14), (8, 17), (9, 10), (9, 14), (9, 15), (9, 20), (10, 11), (10, 20), (11, 18), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (13, 14), (13, 17), (13, 19), (14, 15), (14, 17), (15, 16), (15, 18), (15, 20), (16, 18), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [23, 24, 41], [[23, 24, 41]]⟩,
  ⟨[(0, 2)], 1, [22, 26], [[22, 23, 26]]⟩,
  ⟨[], 1, [27, 40], [[26, 27, 40]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 40]]⟩,
  ⟨[(0, 5)], 2, [33, 38], [[37, 38, 41], [33, 34, 37]]⟩,
  ⟨[(3, 5)], 1, [28, 44], [[27, 28, 44]]⟩,
  ⟨[(5, 6)], 1, [25, 30], [[25, 28, 30]]⟩,
  ⟨[], 1, [29, 32], [[29, 30, 32]]⟩,
  ⟨[(5, 7)], 2, [31, 43], [[43, 44, 47], [31, 32, 47]]⟩,
  ⟨[(7, 8)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(7, 8)], 2, [4, 42], [[42, 43, 45], [4, 5, 45]]⟩,
  ⟨[(0, 8)], 2, [36], [[35, 36, 42]]⟩,
  ⟨[(0, 7)], 2, [3, 7], [[3, 4, 8], [7, 8, 36]]⟩,
  ⟨[(4, 8)], 1, [12, 13], [[12, 13, 33]]⟩,
  ⟨[(4, 9)], 2, [6, 9], [[6, 7, 10], [9, 10, 12]]⟩,
  ⟨[(3, 8), (4, 9)], 2, [14, 46], [[38, 39, 46], [13, 14, 39]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 46]]⟩,
  ⟨[(1, 10)], 2, [17, 20], [[17, 18, 21], [20, 21, 24]]⟩,
  ⟨[(1, 9), (8, 10)], 2, [11, 15], [[11, 14, 16], [15, 16, 19]]⟩,
  ⟨[(1, 7), (2, 3), (3, 4), (4, 9), (5, 10), (6, 7), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 8777, 9603657, 139627081, 17, 297545, 4, 16969, 273844809],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [15], [], [], [10], [], [7], [], [7, 8], [], [], [], [0], [], [], [0, 1], [], [2], [], [], [2, 3], [], [26], [], [], [], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [19, 20], [7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 22, 23, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 22, 23, 24, 25, 26, 27], [10, 11], [0, 1, 2, 3, 4, 5, 6, 22, 27], [0, 1, 4, 5, 6], [6], [25, 26], [2, 3, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22, 23, 24, 25, 26, 27], [21], [14, 15], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2881


open D2881
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2881
namespace Bench.D2883
namespace D2883
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (0, 19), (1, 2), (1, 19), (1, 20), (2, 3), (2, 20), (3, 4), (3, 18), (3, 20), (4, 5), (4, 14), (4, 18), (5, 6), (5, 14), (5, 15), (6, 7), (6, 15), (6, 16), (7, 8), (7, 16), (8, 9), (8, 16), (8, 17), (9, 10), (9, 17), (10, 11), (10, 12), (10, 17), (11, 12), (11, 13), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 18), (13, 19), (14, 15), (14, 18), (15, 16), (16, 17), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[(0, 1)], 1, [3, 40], [[2, 3, 40]]⟩,
  ⟨[], 1, [39, 45], [[39, 40, 45]]⟩,
  ⟨[(2, 3)], 1, [38, 42], [[38, 39, 42]]⟩,
  ⟨[(0, 4)], 2, [31, 34], [[33, 34, 38], [31, 32, 33]]⟩,
  ⟨[], 1, [35, 41], [[34, 35, 41]]⟩,
  ⟨[(4, 5)], 1, [36, 43], [[35, 36, 43]]⟩,
  ⟨[(3, 6)], 1, [28, 29], [[28, 29, 31]]⟩,
  ⟨[(5, 6)], 2, [30, 44], [[29, 30, 37], [36, 37, 44]]⟩,
  ⟨[(0, 7)], 1, [13, 14], [[13, 14, 42]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 14]]⟩,
  ⟨[(2, 8)], 2, [11, 47], [[45, 46, 47], [10, 11, 46]]⟩,
  ⟨[(4, 8), (7, 9)], 2, [12, 17], [[16, 17, 41], [12, 13, 16]]⟩,
  ⟨[(1, 8), (7, 9)], 2, [0, 6], [[0, 3, 5], [5, 6, 47]]⟩,
  ⟨[(3, 8), (7, 9)], 2, [15, 20], [[19, 20, 43], [15, 17, 19]]⟩,
  ⟨[(4, 8), (7, 9)], 2, [4, 7], [[4, 6, 8], [7, 8, 11]]⟩,
  ⟨[(6, 9)], 1, [26, 27], [[26, 27, 30]]⟩,
  ⟨[(0, 9)], 2, [23, 24], [[23, 25, 27], [24, 25, 44]]⟩,
  ⟨[(7, 9)], 2, [18, 21], [[21, 22, 24], [18, 20, 22]]⟩,
  ⟨[(0, 3), (1, 8), (2, 6), (3, 6), (4, 8), (5, 8), (6, 9), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[614765201, 4, 8849, 135825, 1086097, 35951249, 1169, 8, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [9], [], [], [5], [], [], [5, 6], [], [], [15], [], [12], [], [], [8], [], [], [1], [], [0, 1], [], [], [2], [], [], [2, 4], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26], [0, 1, 2, 3, 4, 7, 8, 11, 12, 17, 18, 20, 21], [0, 1, 2, 3, 4, 7, 8, 17, 18, 20], [0, 1, 2, 3, 4, 17, 18], [2, 4, 17], [5, 6, 9, 10, 13, 14, 15, 16, 24, 25, 26], [5, 6, 9, 10, 13, 14, 25, 26], [26], [11, 12], [15, 16], [7, 8], [0, 1, 3], [5, 6, 9, 10, 13, 14], [5, 6, 14], [9, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2883


open D2883
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2883
namespace Bench.D2884
namespace D2884
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 13), (1, 2), (1, 13), (2, 3), (2, 13), (2, 14), (3, 4), (3, 14), (3, 15), (4, 5), (4, 15), (4, 16), (5, 6), (5, 16), (6, 7), (6, 16), (6, 17), (7, 8), (7, 17), (8, 9), (8, 17), (8, 18), (9, 10), (9, 18), (9, 19), (9, 20), (10, 11), (10, 20), (11, 12), (11, 20), (12, 13), (12, 19), (12, 20), (13, 14), (13, 19), (14, 15), (14, 19), (15, 16), (15, 18), (15, 19), (16, 17), (16, 18), (17, 18), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 37, 39], [[36, 37, 39]]⟩,
  ⟨[(1, 2)], 1, [33, 34], [[33, 34, 37]]⟩,
  ⟨[(2, 3)], 1, [2, 3], [[2, 3, 33]]⟩,
  ⟨[], 1, [0, 5], [[0, 3, 5]]⟩,
  ⟨[(0, 4)], 2, [4, 8], [[4, 5, 7], [7, 8, 36]]⟩,
  ⟨[(3, 5)], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(2, 4)], 2, [32, 47], [[31, 32, 35], [34, 35, 47]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 47]]⟩,
  ⟨[(5, 6)], 1, [26, 46], [[26, 27, 46]]⟩,
  ⟨[(1, 6)], 2, [38, 41], [[41, 42, 46], [38, 39, 42]]⟩,
  ⟨[(4, 6), (5, 7)], 2, [25, 29], [[29, 30, 32], [25, 28, 30]]⟩,
  ⟨[(3, 6), (4, 7)], 2, [6, 11], [[6, 8, 10], [10, 11, 38]]⟩,
  ⟨[(1, 7)], 1, [22, 24], [[22, 24, 26]]⟩,
  ⟨[], 1, [23, 45], [[23, 24, 45]]⟩,
  ⟨[(5, 8)], 2, [40, 43], [[40, 41, 44], [43, 44, 45]]⟩,
  ⟨[(1, 9)], 2, [9, 14], [[13, 14, 40], [9, 11, 13]]⟩,
  ⟨[(1, 9)], 1, [18, 19], [[18, 19, 43]]⟩,
  ⟨[(5, 9)], 2, [17, 20], [[17, 19, 21], [20, 21, 23]]⟩,
  ⟨[(1, 9), (5, 10)], 2, [12, 15], [[15, 16, 18], [12, 14, 16]]⟩,
  ⟨[(1, 2), (2, 6), (3, 8), (4, 9), (5, 10), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 273, 2129, 16977, 561745, 17994321, 139629137, 273846865],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [24], [], [22, 24], [], [], [11], [], [], [6], [], [], [1], [], [0, 1], [], [], [2], [], [2, 3], [], [], [10], [], [], [], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27], [13, 14], [25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27], [22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 22, 23, 24, 27], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 17], [0, 1, 4], [0, 1, 2, 3, 4, 8, 9], [2, 3, 9], [10, 17], [18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2884


open D2884
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2884
namespace Bench.D2897
namespace D2897
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 14), (0, 20), (1, 2), (1, 14), (2, 3), (2, 12), (2, 13), (2, 14), (3, 4), (3, 13), (4, 5), (4, 13), (4, 17), (5, 6), (5, 16), (5, 17), (6, 7), (6, 15), (6, 16), (7, 8), (7, 15), (8, 9), (8, 12), (8, 15), (8, 19), (8, 21), (9, 10), (9, 21), (10, 11), (10, 20), (10, 21), (11, 20), (12, 13), (12, 14), (12, 15), (12, 18), (12, 19), (13, 17), (13, 18), (14, 19), (14, 20), (15, 16), (15, 18), (16, 17), (16, 18), (17, 18), (19, 20), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 5, 9], [[4, 5, 9]]⟩,
  ⟨[], 1, [7, 35], [[7, 9, 35]]⟩,
  ⟨[], 1, [38, 41], [[35, 38, 41]]⟩,
  ⟨[], 1, [42, 48], [[41, 42, 48]]⟩,
  ⟨[(1, 5)], 2, [0, 3], [[0, 2, 5], [2, 3, 42]]⟩,
  ⟨[(3, 5)], 1, [24, 26], [[24, 26, 38]]⟩,
  ⟨[(1, 5)], 2, [27, 50], [[48, 49, 50], [26, 27, 49]]⟩,
  ⟨[(2, 6)], 1, [8, 34], [[7, 8, 34]]⟩,
  ⟨[(1, 7)], 1, [25, 36], [[24, 25, 36]]⟩,
  ⟨[(1, 7)], 2, [40, 44], [[34, 37, 40], [36, 37, 44]]⟩,
  ⟨[(3, 8)], 1, [33], [[1, 3, 33]]⟩,
  ⟨[(2, 7)], 2, [30, 32], [[31, 32, 50], [30, 31, 33]]⟩,
  ⟨[(2, 8)], 1, [39, 47], [[39, 40, 47]]⟩,
  ⟨[(3, 8)], 2, [43, 45], [[45, 46, 47], [43, 44, 46]]⟩,
  ⟨[(3, 9)], 1, [13, 14], [[13, 14, 39]]⟩,
  ⟨[(3, 9)], 2, [12, 16], [[12, 14, 17], [16, 17, 45]]⟩,
  ⟨[(8, 9)], 2, [15, 19], [[19, 20, 43], [15, 16, 20]]⟩,
  ⟨[(1, 9)], 2, [18, 21], [[21, 22, 25], [18, 19, 22]]⟩,
  ⟨[(3, 9), (6, 10)], 2, [6, 10], [[6, 8, 11], [10, 11, 13]]⟩,
  ⟨[(2, 9), (5, 10)], 2, [23, 28], [[23, 27, 29], [28, 29, 32]]⟩,
  ⟨[(0, 4), (1, 4), (3, 5), (4, 8), (5, 8), (6, 8), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 273, 4, 562257, 70737, 17489, 137438953617, 69506129, 8, 136614993],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [24], [], [], [], [24, 29], [], [2], [], [2, 3], [], [], [], [8], [], [], [7], [], [5], [], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20], [4, 5], [], [], [], [0], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [20], [24, 28, 29], [2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 20], [], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 23], [2, 3, 10], [17, 20], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 23, 24, 27, 28, 29], [25], [6, 7], [2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 17, 20], [8, 9], [2, 3, 8, 9, 10, 11, 13, 17, 20], [2, 3, 10, 13, 17, 20], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29], [22], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2897


open D2897
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2897
namespace Bench.D2927
namespace D2927
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 16), (3, 4), (3, 12), (3, 16), (4, 5), (4, 12), (5, 6), (5, 12), (5, 13), (6, 7), (6, 13), (7, 8), (7, 13), (7, 14), (8, 9), (8, 14), (8, 17), (9, 10), (9, 17), (10, 11), (10, 17), (10, 19), (11, 18), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (13, 14), (14, 15), (14, 17), (15, 16), (15, 17), (15, 18), (15, 19), (16, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 42], [[4, 5, 42]]⟩,
  ⟨[], 1, [38, 40], [[38, 40, 42]]⟩,
  ⟨[(0, 3)], 2, [30, 41], [[29, 30, 44], [40, 41, 44]]⟩,
  ⟨[(3, 4)], 1, [26, 28], [[26, 28, 30]]⟩,
  ⟨[(3, 4)], 2, [27, 39], [[27, 28, 43], [39, 41, 43]]⟩,
  ⟨[], 1, [36, 37], [[36, 37, 39]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 37]]⟩,
  ⟨[(4, 6)], 2, [21, 24], [[24, 25, 27], [21, 23, 25]]⟩,
  ⟨[(0, 6), (5, 7)], 2, [32, 34], [[33, 34, 38], [32, 33, 36]]⟩,
  ⟨[(6, 7)], 1, [31, 35], [[31, 32, 35]]⟩,
  ⟨[(4, 7)], 2, [18, 19], [[19, 20, 35], [18, 20, 22]]⟩,
  ⟨[(4, 8)], 1, [14, 15], [[14, 15, 31]]⟩,
  ⟨[(4, 8)], 2, [13, 16], [[13, 15, 17], [16, 17, 19]]⟩,
  ⟨[(4, 9)], 1, [11, 12], [[11, 12, 14]]⟩,
  ⟨[(6, 9)], 2, [8, 10], [[8, 9, 12], [9, 10, 34]]⟩,
  ⟨[(2, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(0, 1), (1, 9), (2, 10), (3, 10), (4, 6), (5, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 35145, 1124681, 8589935177, 17, 8726857, 4, 287648073],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [24], [], [0], [], [], [0, 1], [], [2], [], [2, 4], [], [], [5], [], [5, 6], [], [], [9], [], [], [14], [], [13, 14], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [19], [2, 4, 7], [2, 4, 5, 6, 7, 8, 10], [], [0, 1, 3], [5, 6, 8], [2, 4, 5, 6, 7, 8, 10, 12], [9, 15], [0, 1, 3, 11], [2, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16], [0, 1, 3, 11, 22, 23, 24], [2, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18], [23, 24], [13, 14, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2927


open D2927
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2927
namespace Bench.D2928
namespace D2928
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 13), (1, 2), (1, 13), (1, 14), (1, 15), (2, 3), (2, 15), (3, 4), (3, 15), (3, 16), (4, 5), (4, 16), (5, 6), (5, 16), (5, 17), (6, 7), (6, 17), (6, 18), (7, 8), (7, 18), (8, 9), (8, 18), (8, 20), (9, 10), (9, 20), (10, 11), (10, 12), (10, 20), (11, 12), (12, 13), (12, 19), (12, 20), (13, 14), (13, 19), (14, 15), (14, 17), (14, 18), (14, 19), (15, 16), (15, 17), (16, 17), (17, 18), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 47], [[33, 34, 47]]⟩,
  ⟨[(0, 2)], 1, [32, 36], [[32, 33, 36]]⟩,
  ⟨[(0, 3)], 1, [45, 46], [[45, 46, 47]]⟩,
  ⟨[(0, 4)], 2, [35, 39], [[35, 36, 40], [39, 40, 45]]⟩,
  ⟨[(0, 4)], 1, [24, 25], [[24, 25, 46]]⟩,
  ⟨[], 1, [23, 27], [[23, 25, 27]]⟩,
  ⟨[(1, 5)], 2, [26, 29], [[26, 27, 30], [29, 30, 34]]⟩,
  ⟨[(4, 6)], 1, [21, 22], [[21, 22, 24]]⟩,
  ⟨[], 1, [18, 20], [[18, 20, 22]]⟩,
  ⟨[(0, 7)], 2, [19, 38], [[19, 20, 44], [38, 39, 44]]⟩,
  ⟨[(4, 8)], 1, [28, 31], [[28, 29, 31]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(2, 8)], 2, [3], [[2, 3, 32]]⟩,
  ⟨[(3, 7)], 2, [0, 6], [[5, 6, 35], [0, 3, 5]]⟩,
  ⟨[(4, 7)], 2, [7, 42], [[6, 7, 37], [37, 38, 42]]⟩,
  ⟨[(3, 8)], 1, [15, 17], [[15, 17, 19]]⟩,
  ⟨[(3, 8)], 2, [16, 41], [[16, 17, 43], [41, 42, 43]]⟩,
  ⟨[], 1, [11, 12], [[11, 12, 41]]⟩,
  ⟨[(7, 10)], 2, [4, 8], [[4, 7, 9], [8, 9, 11]]⟩,
  ⟨[(7, 9), (8, 10)], 2, [10, 13], [[10, 12, 14], [13, 14, 16]]⟩,
  ⟨[(0, 4), (1, 7), (2, 8), (3, 9), (4, 10), (5, 9), (6, 10), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 65, 129, 4369, 140561, 1090833, 8589934596, 35955985],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [11], [], [], [], [2], [], [2, 3], [], [], [0], [], [0, 1], [], [], [7], [], [], [17], [], [17, 18], [], [], [21], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [19, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [12], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27], [10, 11], [12, 26], [8], [0, 1, 2, 3, 4, 5, 6, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16], [10, 11, 12, 23, 26], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6], [0, 1, 5], [7, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 23, 24, 26], [17, 18, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 22, 23, 24, 25, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2928


open D2928
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2928
noncomputable def D2875seed1_0 := weave 18 Bench.D2875.init Bench.D2880.init
noncomputable def D2875seed1_1 := weave 18 Bench.D2881.init Bench.D2883.init
noncomputable def D2875seed1_2 := weave 18 Bench.D2884.init Bench.D2897.init
noncomputable def D2875seed1_3 := weave 18 Bench.D2927.init Bench.D2928.init
noncomputable def D2875seed2_0 := weave 19 D2875seed1_0 D2875seed1_1
noncomputable def D2875seed2_1 := weave 19 D2875seed1_2 D2875seed1_3
noncomputable def D2875seed3_0 := weave 20 D2875seed2_0 D2875seed2_1
theorem D2875v0 : Verified Wide12x3.dims Wide12x3.wires D2875seed3_0 0 D2875seed3_0 := start _ _ _
theorem D2875ck8 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 8 D2875seed3_0 = true := by decide +kernel
theorem D2875v8 : Verified Wide12x3.dims Wide12x3.wires D2875seed3_0 8 (validMask Wide12x3.dims) := chunk_verified (n:=8) Wide12x3.good Wide12x3.perm D2875v0 D2875ck8
theorem D2875split3_0 : Full Wide12x2.dims Wide12x2.wires D2875seed2_0 8 ∧ Full Wide12x2.dims Wide12x2.wires D2875seed2_1 8 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D2875v8
theorem D2875split2_0 : Full Wide12x1.dims Wide12x1.wires D2875seed1_0 8 ∧ Full Wide12x1.dims Wide12x1.wires D2875seed1_1 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2875split3_0.1
theorem D2875split2_1 : Full Wide12x1.dims Wide12x1.wires D2875seed1_2 8 ∧ Full Wide12x1.dims Wide12x1.wires D2875seed1_3 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2875split3_0.2
theorem D2875split1_0 : Full gs net Bench.D2875.init 8 ∧ Full gs net Bench.D2880.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2875split2_0.1
theorem D2875split1_1 : Full gs net Bench.D2881.init 8 ∧ Full gs net Bench.D2883.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2875split2_0.2
theorem D2875split1_2 : Full gs net Bench.D2884.init 8 ∧ Full gs net Bench.D2897.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2875split2_1.1
theorem D2875split1_3 : Full gs net Bench.D2927.init 8 ∧ Full gs net Bench.D2928.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2875split2_1.2
theorem Bench.D2875.result : Certified Bench.D2875.D2875.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2875.program_ok routing D2875split1_0.1
#print axioms Bench.D2875.result
theorem Bench.D2880.result : Certified Bench.D2880.D2880.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2880.program_ok routing D2875split1_0.2
#print axioms Bench.D2880.result
theorem Bench.D2881.result : Certified Bench.D2881.D2881.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2881.program_ok routing D2875split1_1.1
#print axioms Bench.D2881.result
theorem Bench.D2883.result : Certified Bench.D2883.D2883.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2883.program_ok routing D2875split1_1.2
#print axioms Bench.D2883.result
theorem Bench.D2884.result : Certified Bench.D2884.D2884.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2884.program_ok routing D2875split1_2.1
#print axioms Bench.D2884.result
theorem Bench.D2897.result : Certified Bench.D2897.D2897.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2897.program_ok routing D2875split1_2.2
#print axioms Bench.D2897.result
theorem Bench.D2927.result : Certified Bench.D2927.D2927.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2927.program_ok routing D2875split1_3.1
#print axioms Bench.D2927.result
theorem Bench.D2928.result : Certified Bench.D2928.D2928.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2928.program_ok routing D2875split1_3.2
#print axioms Bench.D2928.result
