import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D2824
namespace D2824
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 15), (1, 19), (2, 3), (2, 12), (2, 13), (2, 14), (2, 15), (3, 4), (3, 12), (4, 5), (4, 12), (4, 16), (5, 6), (5, 16), (6, 7), (6, 16), (6, 17), (7, 8), (7, 17), (8, 9), (8, 14), (8, 17), (8, 18), (9, 10), (9, 18), (9, 20), (10, 11), (10, 20), (11, 19), (11, 20), (12, 13), (12, 16), (13, 14), (13, 16), (13, 17), (14, 15), (14, 17), (14, 18), (15, 18), (15, 19), (15, 20), (16, 17), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [9, 10, 39], [[9, 10, 39]]⟩,
  ⟨[(1, 2)], 1, [3, 4], [[3, 4, 10]]⟩,
  ⟨[], 1, [5, 43], [[4, 5, 43]]⟩,
  ⟨[(1, 4)], 1, [41, 42], [[39, 41, 42]]⟩,
  ⟨[(1, 4)], 2, [46, 47], [[42, 44, 46], [43, 44, 47]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 47]]⟩,
  ⟨[(4, 6)], 1, [28, 29], [[28, 29, 46]]⟩,
  ⟨[(4, 6)], 2, [27, 30], [[30, 31, 33], [27, 29, 31]]⟩,
  ⟨[(5, 7)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(3, 6)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(1, 6)], 1, [24, 26], [[24, 26, 41]]⟩,
  ⟨[(6, 7)], 1, [25, 40], [[24, 25, 40]]⟩,
  ⟨[(0, 7)], 2, [8, 38], [[36, 38, 40], [8, 9, 36]]⟩,
  ⟨[(4, 7), (6, 8)], 2, [23], [[23, 26, 28]]⟩,
  ⟨[(0, 7)], 1, [21, 22], [[21, 22, 25]]⟩,
  ⟨[(6, 8)], 1, [37, 45], [[37, 38, 45]]⟩,
  ⟨[(6, 8)], 2, [18, 19], [[18, 20, 22], [19, 20, 45]]⟩,
  ⟨[(4, 8), (6, 9)], 2, [7, 35], [[7, 8, 34], [34, 35, 37]]⟩,
  ⟨[(8, 9)], 1, [6, 12], [[6, 7, 12]]⟩,
  ⟨[(8, 9)], 2, [11, 15], [[11, 12, 14], [14, 15, 35]]⟩,
  ⟨[(6, 9)], 2, [13, 16], [[13, 15, 17], [16, 17, 19]]⟩,
  ⟨[(0, 1), (1, 2), (2, 8), (3, 6), (4, 9), (5, 10), (6, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 265, 521, 17, 34889, 1124425, 69544009, 4, 547694665],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [16], [], [], [], [], [26], [], [4], [], [2, 4], [], [], [0], [], [0, 1], [], [], [7], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14], [7, 10], [], [], [11], [], [], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [18, 19], [5], [2, 3, 4], [13], [2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 8, 9], [26, 27], [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 24, 26, 27], [16, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 22, 24, 26, 27], [0, 1, 8], [11, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2824


open D2824
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2824
namespace Bench.D2827
namespace D2827
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 16), (3, 4), (3, 13), (3, 16), (4, 5), (4, 12), (4, 13), (5, 6), (5, 12), (5, 14), (6, 7), (6, 14), (7, 8), (7, 14), (7, 19), (8, 9), (8, 19), (9, 10), (9, 17), (9, 19), (10, 11), (10, 15), (10, 17), (11, 15), (11, 18), (12, 13), (12, 14), (12, 15), (12, 17), (13, 15), (13, 16), (13, 18), (14, 17), (14, 19), (15, 17), (15, 18), (16, 18), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [9, 10, 37], [[9, 10, 37]]⟩,
  ⟨[(1, 2)], 1, [6, 7], [[6, 7, 10]]⟩,
  ⟨[(1, 3)], 1, [38, 43], [[37, 38, 43]]⟩,
  ⟨[(1, 3)], 2, [3, 5], [[4, 5, 43], [3, 4, 7]]⟩,
  ⟨[(0, 4)], 1, [8, 13], [[8, 9, 13]]⟩,
  ⟨[], 1, [12, 32], [[12, 13, 32]]⟩,
  ⟨[(1, 5)], 2, [34, 42], [[32, 34, 36], [36, 38, 42]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 42]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(0, 6)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(0, 6)], 1, [27, 28], [[27, 28, 30]]⟩,
  ⟨[(5, 6)], 2, [29, 35], [[28, 29, 41], [34, 35, 41]]⟩,
  ⟨[(1, 7)], 1, [11, 15], [[11, 12, 15]]⟩,
  ⟨[(1, 7)], 2, [16, 39], [[15, 16, 33], [33, 35, 39]]⟩,
  ⟨[], 1, [40, 44], [[39, 40, 44]]⟩,
  ⟨[(6, 8)], 2, [24, 26], [[25, 26, 44], [24, 25, 29]]⟩,
  ⟨[(6, 9)], 1, [20, 21], [[20, 21, 40]]⟩,
  ⟨[(6, 9)], 2, [19, 22], [[22, 23, 26], [19, 21, 23]]⟩,
  ⟨[(6, 9), (7, 10)], 2, [14, 17], [[17, 18, 20], [14, 16, 18]]⟩,
  ⟨[(1, 3), (3, 4), (5, 9), (6, 10), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4425, 585, 67913, 290081097, 17, 38422857, 4, 2246985],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [14], [], [22], [], [], [22, 24], [], [], [20], [], [10], [], [], [1], [], [0, 1], [], [], [3], [], [], [2, 3], [], [], [6], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [19, 20], [8, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 19, 20], [22, 24, 25], [14, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 7], [0, 1, 4], [6, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25], [14, 21], [2, 3, 5]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2827


open D2827
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2827
namespace Bench.D2854
namespace D2854
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (0, 20), (1, 2), (1, 20), (2, 3), (2, 18), (2, 20), (3, 4), (3, 18), (4, 5), (4, 12), (4, 14), (4, 18), (5, 6), (5, 14), (6, 7), (6, 13), (6, 14), (7, 8), (7, 13), (7, 17), (8, 9), (8, 17), (9, 10), (9, 16), (9, 17), (10, 11), (10, 16), (11, 12), (11, 15), (11, 16), (11, 19), (12, 13), (12, 14), (12, 15), (12, 18), (12, 19), (13, 14), (13, 15), (13, 17), (15, 16), (15, 17), (16, 17), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [30, 33, 38], [[30, 33, 38]]⟩,
  ⟨[], 1, [37, 45], [[37, 38, 45]]⟩,
  ⟨[(2, 3)], 1, [12, 14], [[12, 14, 37]]⟩,
  ⟨[(3, 4)], 1, [13, 35], [[12, 13, 35]]⟩,
  ⟨[(0, 5)], 1, [31, 36], [[30, 31, 36]]⟩,
  ⟨[(0, 5)], 2, [39, 40], [[34, 36, 40], [34, 35, 39]]⟩,
  ⟨[], 1, [41, 43], [[40, 41, 43]]⟩,
  ⟨[(0, 6)], 2, [32, 44], [[31, 32, 42], [42, 43, 44]]⟩,
  ⟨[(1, 7)], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(2, 6)], 2, [3, 46], [[2, 3, 47], [45, 46, 47]]⟩,
  ⟨[(5, 7)], 1, [18, 19], [[18, 19, 39]]⟩,
  ⟨[(4, 7)], 2, [11, 15], [[15, 16, 19], [11, 13, 16]]⟩,
  ⟨[(3, 8)], 1, [9, 10], [[9, 10, 14]]⟩,
  ⟨[(5, 8)], 2, [6, 8], [[6, 7, 10], [7, 8, 46]]⟩,
  ⟨[(0, 8), (4, 9)], 2, [17, 22], [[17, 18, 21], [21, 22, 41]]⟩,
  ⟨[(4, 8), (6, 9)], 2, [0, 4], [[0, 3, 5], [4, 5, 8]]⟩,
  ⟨[(6, 9)], 1, [20, 24], [[20, 22, 24]]⟩,
  ⟨[(1, 9)], 2, [23, 26], [[26, 27, 44], [23, 24, 27]]⟩,
  ⟨[(2, 9)], 2, [25, 28], [[25, 26, 29], [28, 29, 32]]⟩,
  ⟨[(0, 8), (1, 6), (2, 8), (3, 5), (4, 7), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4689, 297553, 8785, 2459077201, 76712529, 4360785, 145, 4, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [5], [], [], [5, 6], [], [9], [], [], [], [9, 11], [], [13], [], [], [12, 13], [], [7], [], [], [4], [], [], [3, 4], [], [0], [0, 1, 2, 3, 4, 7, 8, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24], [], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [12, 13, 14, 22, 24], [24], [0, 1, 2, 3, 4, 7, 8, 12, 13, 14, 18, 19, 20, 21, 22, 24], [9, 11, 25], [5, 6, 9, 10, 11, 15, 16, 25, 26], [12, 13, 14], [0, 1, 2, 3, 4, 7, 8, 18, 19, 20], [7, 8], [0, 1, 18], [0, 1, 2, 3, 4, 18, 19], [2, 3, 4], [5, 6, 10, 15, 16], [5, 6, 10], [15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2854


open D2854
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2854
namespace Bench.D2863
namespace D2863
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 12), (0, 17), (0, 19), (1, 2), (1, 12), (1, 13), (2, 3), (2, 13), (3, 4), (3, 13), (3, 14), (4, 5), (4, 14), (5, 6), (5, 14), (5, 15), (6, 7), (6, 15), (7, 8), (7, 15), (7, 16), (8, 9), (8, 16), (8, 18), (9, 10), (9, 18), (10, 11), (10, 18), (10, 19), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (14, 15), (15, 16), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 4, 43], [[3, 4, 43]]⟩,
  ⟨[(0, 2)], 1, [2, 36], [[2, 3, 36]]⟩,
  ⟨[(0, 3)], 1, [42, 44], [[42, 43, 44]]⟩,
  ⟨[(0, 4)], 2, [35, 41], [[40, 41, 42], [35, 36, 40]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 41]]⟩,
  ⟨[(4, 5)], 1, [20, 22], [[20, 22, 24]]⟩,
  ⟨[(3, 5)], 2, [21, 34], [[21, 22, 39], [34, 35, 39]]⟩,
  ⟨[(2, 6)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[], 1, [7, 32], [[6, 7, 32]]⟩,
  ⟨[(2, 7)], 2, [37, 38], [[33, 34, 38], [32, 33, 37]]⟩,
  ⟨[(1, 8)], 1, [31], [[1, 4, 31]]⟩,
  ⟨[(0, 7)], 2, [28, 29], [[29, 30, 44], [28, 30, 31]]⟩,
  ⟨[(4, 7)], 2, [23, 26], [[26, 27, 29], [23, 25, 27]]⟩,
  ⟨[(5, 8)], 1, [18, 19], [[18, 19, 21]]⟩,
  ⟨[(1, 8)], 2, [15, 16], [[15, 17, 19], [16, 17, 38]]⟩,
  ⟨[(0, 9)], 1, [11, 12], [[11, 12, 37]]⟩,
  ⟨[(0, 9)], 2, [10, 13], [[10, 12, 14], [13, 14, 16]]⟩,
  ⟨[(0, 9), (2, 10)], 2, [5, 8], [[8, 9, 11], [5, 7, 9]]⟩,
  ⟨[(0, 6), (1, 9), (2, 10), (3, 6), (4, 10), (5, 8), (6, 9), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 129, 4385, 140577, 4498721, 8, 34907425, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [], [16], [], [], [1], [], [0, 1], [], [], [2], [], [2, 3], [], [], [5], [], [5, 7], [], [], [19], [], [], [9], [], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [15, 16], [0, 1, 4, 14, 15, 16], [0, 1, 2, 3, 4, 6, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15, 16, 17, 18], [24], [0, 1, 4], [2, 3, 6], [5, 7, 17], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15, 16, 17, 18, 22, 24], [19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24], [25], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2863


open D2863
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2863
namespace Bench.D2865
namespace D2865
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 15), (1, 18), (2, 3), (2, 14), (2, 15), (3, 4), (3, 14), (4, 5), (4, 13), (4, 14), (5, 6), (5, 13), (6, 7), (6, 12), (6, 13), (7, 8), (7, 12), (7, 17), (8, 9), (8, 17), (9, 10), (9, 16), (9, 17), (9, 19), (10, 11), (10, 19), (11, 18), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (14, 15), (15, 16), (15, 18), (16, 17), (16, 18), (16, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [42, 43, 44], [[42, 43, 44]]⟩,
  ⟨[(0, 2)], 1, [39, 40], [[39, 40, 42]]⟩,
  ⟨[(1, 3)], 1, [25, 27], [[25, 27, 43]]⟩,
  ⟨[(3, 4)], 1, [26, 41], [[25, 26, 41]]⟩,
  ⟨[(2, 4)], 2, [34, 36], [[34, 35, 39], [35, 36, 41]]⟩,
  ⟨[(0, 5)], 1, [30, 31], [[30, 31, 44]]⟩,
  ⟨[(5, 6)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(1, 5)], 2, [0, 4], [[0, 2, 5], [4, 5, 40]]⟩,
  ⟨[(1, 5), (3, 6)], 2, [24, 28], [[24, 27, 29], [28, 29, 31]]⟩,
  ⟨[(4, 6)], 1, [33, 38], [[33, 34, 38]]⟩,
  ⟨[(3, 6)], 2, [3, 7], [[7, 8, 38], [3, 4, 8]]⟩,
  ⟨[(2, 7)], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[(0, 7)], 2, [19, 20], [[19, 21, 23], [20, 21, 36]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 20]]⟩,
  ⟨[(3, 8)], 2, [18, 37], [[17, 18, 32], [32, 33, 37]]⟩,
  ⟨[(2, 9)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(2, 9)], 2, [9, 12], [[12, 13, 37], [9, 10, 13]]⟩,
  ⟨[(8, 9)], 2, [11, 14], [[11, 12, 15], [14, 15, 18]]⟩,
  ⟨[(0, 1), (1, 6), (3, 8), (4, 9), (5, 10), (6, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[150089, 4681, 137, 17, 38357577, 2181705, 4, 139020873],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [16], [], [], [12], [], [4], [], [], [3, 4], [], [0], [], [], [0, 1], [], [7], [], [], [8], [], [], [8, 10], [], [], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25], [14, 15], [0, 1, 5], [0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 11, 12, 13], [7, 8, 9, 10, 21, 22], [7, 9], [2, 3, 4], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 21, 22], [16, 17], [8, 10, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 20, 21, 22, 24], [23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 20, 21, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2865


open D2865
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2865
namespace Bench.D2873
namespace D2873
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 13), (1, 2), (1, 13), (1, 14), (2, 3), (2, 14), (2, 15), (3, 4), (3, 15), (3, 16), (4, 5), (4, 16), (5, 6), (5, 16), (5, 17), (6, 7), (6, 17), (7, 8), (7, 17), (7, 18), (8, 9), (8, 18), (8, 19), (9, 10), (9, 19), (10, 11), (10, 12), (10, 19), (10, 20), (11, 12), (12, 13), (12, 20), (13, 14), (13, 20), (14, 15), (14, 19), (14, 20), (15, 16), (15, 18), (15, 19), (16, 17), (16, 18), (17, 18), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 39, 47], [[38, 39, 47]]⟩,
  ⟨[(1, 2)], 1, [35, 36], [[35, 36, 39]]⟩,
  ⟨[(2, 3)], 1, [5, 6], [[5, 6, 35]]⟩,
  ⟨[], 1, [4, 8], [[4, 6, 8]]⟩,
  ⟨[(0, 4)], 2, [9, 42], [[8, 9, 37], [37, 38, 42]]⟩,
  ⟨[(2, 5)], 1, [33, 34], [[33, 34, 36]]⟩,
  ⟨[(5, 6)], 1, [2, 3], [[2, 3, 33]]⟩,
  ⟨[(6, 7)], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(5, 6)], 2, [28, 31], [[28, 29, 32], [29, 31, 34]]⟩,
  ⟨[(3, 6), (5, 7)], 2, [0], [[0, 3, 5]]⟩,
  ⟨[(2, 6)], 1, [41, 46], [[41, 42, 46]]⟩,
  ⟨[(6, 7)], 1, [40, 44], [[40, 41, 44]]⟩,
  ⟨[(4, 8)], 2, [7, 12], [[7, 9, 11], [11, 12, 40]]⟩,
  ⟨[(1, 7), (5, 8)], 2, [30], [[30, 31, 47]]⟩,
  ⟨[(6, 7)], 1, [24, 25], [[24, 25, 46]]⟩,
  ⟨[(6, 7)], 2, [23, 26], [[23, 25, 27], [26, 27, 30]]⟩,
  ⟨[(6, 8)], 1, [20, 22], [[20, 22, 24]]⟩,
  ⟨[(4, 8)], 2, [21, 43], [[43, 44, 45], [21, 22, 45]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 43]]⟩,
  ⟨[(8, 9)], 2, [15, 18], [[15, 17, 19], [18, 19, 21]]⟩,
  ⟨[(5, 9), (8, 10)], 2, [10, 13], [[10, 12, 14], [13, 14, 16]]⟩,
  ⟨[(0, 2), (1, 2), (3, 9), (4, 10), (6, 8), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 65, 529, 4241, 140433, 4498577, 34907281, 2224333969],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [16], [], [], [24], [], [], [12], [], [], [0], [], [0, 1], [], [], [2], [], [2, 3], [], [], [7], [], [], [8], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27], [8, 9], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27], [16, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24, 25, 26, 27], [22, 24], [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22, 23, 24, 27], [12, 13], [0, 1, 2, 3, 4, 5, 6, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6], [2, 3, 6], [7, 10], [8, 9, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2873


open D2873
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2873
namespace Bench.D2876
namespace D2876
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 14), (0, 19), (1, 2), (1, 14), (2, 3), (2, 12), (2, 13), (2, 14), (3, 4), (3, 13), (4, 5), (4, 13), (4, 20), (5, 6), (5, 20), (6, 7), (6, 16), (6, 20), (7, 8), (7, 15), (7, 16), (8, 9), (8, 15), (9, 10), (9, 12), (9, 15), (9, 18), (10, 11), (10, 18), (10, 19), (11, 19), (12, 13), (12, 14), (12, 15), (12, 17), (12, 18), (13, 17), (13, 20), (14, 18), (14, 19), (15, 16), (15, 17), (16, 17), (16, 20), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [44, 45, 46], [[44, 45, 46]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 46]]⟩,
  ⟨[(0, 3)], 1, [42, 43], [[42, 43, 44]]⟩,
  ⟨[(2, 3)], 2, [33, 35], [[33, 36, 38], [35, 36, 43]]⟩,
  ⟨[(3, 4)], 1, [7, 8], [[7, 8, 33]]⟩,
  ⟨[(4, 5)], 1, [9, 34], [[7, 9, 34]]⟩,
  ⟨[], 1, [37, 40], [[34, 37, 40]]⟩,
  ⟨[], 1, [41, 47], [[40, 41, 47]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 47]]⟩,
  ⟨[], 1, [29, 32], [[29, 31, 32]]⟩,
  ⟨[], 1, [3], [[1, 3, 32]]⟩,
  ⟨[(7, 9)], 2, [2], [[2, 3, 41]]⟩,
  ⟨[(6, 9)], 2, [25, 26], [[26, 28, 37], [25, 28, 30]]⟩,
  ⟨[(3, 8)], 2, [27], [[26, 27, 35]]⟩,
  ⟨[(5, 7), (6, 8)], 2, [0, 4], [[0, 2, 5], [4, 5, 9]]⟩,
  ⟨[(2, 8)], 1, [21, 22], [[21, 22, 42]]⟩,
  ⟨[(6, 9)], 2, [20, 23], [[20, 21, 24], [23, 24, 27]]⟩,
  ⟨[(1, 8), (6, 9)], 2, [17, 19], [[18, 19, 45], [17, 18, 22]]⟩,
  ⟨[(0, 9)], 1, [13, 14], [[13, 14, 39]]⟩,
  ⟨[(0, 9)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(0, 9), (4, 10)], 2, [6, 10], [[10, 11, 13], [6, 8, 11]]⟩,
  ⟨[(0, 7), (1, 2), (2, 9), (3, 10), (4, 7), (5, 7), (6, 8), (7, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 273, 4, 2266193, 300113, 68719476881, 278041681, 8, 17489],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [10], [], [], [], [10, 11], [], [1], [], [0, 1], [], [], [2], [], [], [2, 3], [], [], [6], [], [7], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 22, 23, 24, 25, 26, 27], [7, 8], [], [], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [22], [10, 11, 21], [0, 1, 2, 3, 4, 5, 6, 9, 22, 23, 24, 25, 26, 27], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 22, 23, 24, 25, 26, 27], [22, 23], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 21, 22, 23, 24, 25, 26, 27], [15], [6, 9], [0, 1, 2, 3, 4, 5, 6, 9, 22, 23, 25, 26, 27], [0, 1, 2, 3, 4, 5, 22, 23, 26, 27], [2, 3, 5], [0, 1, 4, 22, 23, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2876


open D2876
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2876
namespace Bench.D3096
namespace D3096
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 12), (2, 16), (2, 17), (3, 4), (3, 17), (4, 5), (4, 17), (4, 20), (5, 6), (5, 20), (6, 7), (6, 19), (6, 20), (7, 8), (7, 13), (7, 14), (7, 19), (8, 9), (8, 14), (9, 10), (9, 12), (9, 14), (9, 15), (10, 11), (10, 15), (11, 15), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 17), (13, 19), (15, 16), (15, 18), (16, 18), (17, 19), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 4, 8], [[3, 4, 8]]⟩,
  ⟨[], 1, [7, 37], [[7, 8, 37]]⟩,
  ⟨[(1, 3)], 1, [5, 44], [[4, 5, 44]]⟩,
  ⟨[(1, 3)], 2, [36, 43], [[42, 43, 44], [36, 37, 42]]⟩,
  ⟨[(1, 4)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [33], [[1, 2, 33]]⟩,
  ⟨[(1, 4)], 2, [32], [[32, 33, 43]]⟩,
  ⟨[(3, 4)], 1, [27, 29], [[27, 29, 36]]⟩,
  ⟨[(4, 5)], 1, [28, 35], [[27, 28, 35]]⟩,
  ⟨[(2, 6)], 1, [9, 38], [[7, 9, 38]]⟩,
  ⟨[(2, 6)], 2, [39, 40], [[34, 38, 40], [34, 35, 39]]⟩,
  ⟨[(3, 6), (4, 7)], 2, [26, 30], [[26, 29, 31], [30, 31, 32]]⟩,
  ⟨[(4, 7)], 1, [41, 45], [[40, 41, 45]]⟩,
  ⟨[(3, 8)], 2, [22, 23], [[21, 22, 39], [21, 23, 41]]⟩,
  ⟨[(5, 8)], 2, [20, 24], [[24, 25, 28], [20, 22, 25]]⟩,
  ⟨[(3, 8)], 1, [46, 47], [[45, 46, 47]]⟩,
  ⟨[(8, 9)], 1, [13, 14], [[13, 14, 46]]⟩,
  ⟨[(2, 10)], 2, [6, 10], [[6, 9, 11], [10, 11, 13]]⟩,
  ⟨[(5, 9), (8, 10)], 2, [17, 19], [[17, 18, 23], [18, 19, 47]]⟩,
  ⟨[(2, 9)], 2, [12, 15], [[15, 16, 19], [12, 14, 16]]⟩,
  ⟨[(0, 1), (2, 5), (3, 8), (4, 9), (5, 10), (6, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 2266185, 4363337, 554865737, 17, 521, 4, 300105, 17481],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [22], [], [], [27], [], [], [4], [], [4, 5], [], [], [1], [], [], [0, 1], [], [], [], [2], [], [9], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18], [8, 9], [], [], [13], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 15, 17], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19], [26, 27], [17], [10], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12], [2, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 24, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27], [22, 25], [0, 1, 3, 4, 5, 6, 7], [4, 5, 6], [0, 1, 3]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3096


open D3096
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3096
noncomputable def D2824seed1_0 := weave 18 Bench.D2824.init Bench.D2827.init
noncomputable def D2824seed1_1 := weave 18 Bench.D2854.init Bench.D2863.init
noncomputable def D2824seed1_2 := weave 18 Bench.D2865.init Bench.D2873.init
noncomputable def D2824seed1_3 := weave 18 Bench.D2876.init Bench.D3096.init
noncomputable def D2824seed2_0 := weave 19 D2824seed1_0 D2824seed1_1
noncomputable def D2824seed2_1 := weave 19 D2824seed1_2 D2824seed1_3
noncomputable def D2824seed3_0 := weave 20 D2824seed2_0 D2824seed2_1
theorem D2824v0 : Verified Wide12x3.dims Wide12x3.wires D2824seed3_0 0 D2824seed3_0 := start _ _ _
theorem D2824ck9 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 9 D2824seed3_0 = true := by decide +kernel
theorem D2824v9 : Verified Wide12x3.dims Wide12x3.wires D2824seed3_0 9 (validMask Wide12x3.dims) := chunk_verified (n:=9) Wide12x3.good Wide12x3.perm D2824v0 D2824ck9
theorem D2824split3_0 : Full Wide12x2.dims Wide12x2.wires D2824seed2_0 9 ∧ Full Wide12x2.dims Wide12x2.wires D2824seed2_1 9 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D2824v9
theorem D2824split2_0 : Full Wide12x1.dims Wide12x1.wires D2824seed1_0 9 ∧ Full Wide12x1.dims Wide12x1.wires D2824seed1_1 9 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2824split3_0.1
theorem D2824split2_1 : Full Wide12x1.dims Wide12x1.wires D2824seed1_2 9 ∧ Full Wide12x1.dims Wide12x1.wires D2824seed1_3 9 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2824split3_0.2
theorem D2824split1_0 : Full gs net Bench.D2824.init 9 ∧ Full gs net Bench.D2827.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2824split2_0.1
theorem D2824split1_1 : Full gs net Bench.D2854.init 9 ∧ Full gs net Bench.D2863.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2824split2_0.2
theorem D2824split1_2 : Full gs net Bench.D2865.init 9 ∧ Full gs net Bench.D2873.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2824split2_1.1
theorem D2824split1_3 : Full gs net Bench.D2876.init 9 ∧ Full gs net Bench.D3096.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2824split2_1.2
theorem Bench.D2824.result : Certified Bench.D2824.D2824.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2824.program_ok routing D2824split1_0.1
#print axioms Bench.D2824.result
theorem Bench.D2827.result : Certified Bench.D2827.D2827.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2827.program_ok routing D2824split1_0.2
#print axioms Bench.D2827.result
theorem Bench.D2854.result : Certified Bench.D2854.D2854.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2854.program_ok routing D2824split1_1.1
#print axioms Bench.D2854.result
theorem Bench.D2863.result : Certified Bench.D2863.D2863.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2863.program_ok routing D2824split1_1.2
#print axioms Bench.D2863.result
theorem Bench.D2865.result : Certified Bench.D2865.D2865.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2865.program_ok routing D2824split1_2.1
#print axioms Bench.D2865.result
theorem Bench.D2873.result : Certified Bench.D2873.D2873.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2873.program_ok routing D2824split1_2.2
#print axioms Bench.D2873.result
theorem Bench.D2876.result : Certified Bench.D2876.D2876.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2876.program_ok routing D2824split1_3.1
#print axioms Bench.D2876.result
theorem Bench.D3096.result : Certified Bench.D3096.D3096.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3096.program_ok routing D2824split1_3.2
#print axioms Bench.D3096.result
