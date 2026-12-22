import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D2271
namespace D2271
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 19), (3, 4), (3, 17), (3, 19), (4, 5), (4, 17), (5, 6), (5, 14), (5, 17), (6, 7), (6, 14), (7, 8), (7, 12), (7, 14), (7, 16), (8, 9), (8, 12), (8, 13), (9, 10), (9, 13), (10, 11), (10, 13), (10, 18), (11, 18), (11, 20), (12, 13), (12, 15), (12, 16), (13, 15), (13, 18), (13, 19), (14, 16), (14, 17), (15, 16), (15, 17), (15, 19), (16, 17), (17, 19), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [22, 24, 26], [[22, 24, 26]]⟩,
  ⟨[(1, 2)], 1, [23, 32], [[23, 24, 32]]⟩,
  ⟨[], 1, [33, 35], [[32, 33, 35]]⟩,
  ⟨[], 1, [37, 42], [[35, 37, 42]]⟩,
  ⟨[(1, 5)], 1, [25, 28], [[25, 26, 28]]⟩,
  ⟨[(4, 5)], 2, [29, 45], [[28, 29, 36], [36, 37, 45]]⟩,
  ⟨[(2, 6)], 1, [18, 19], [[18, 19, 23]]⟩,
  ⟨[(3, 6)], 2, [21, 40], [[33, 34, 40], [19, 21, 34]]⟩,
  ⟨[], 1, [41, 43], [[40, 41, 43]]⟩,
  ⟨[(6, 7)], 2, [20, 39], [[38, 39, 43], [20, 21, 38]]⟩,
  ⟨[(1, 7), (6, 8)], 2, [44], [[41, 42, 44]]⟩,
  ⟨[(2, 7)], 1, [46, 47], [[45, 46, 47]]⟩,
  ⟨[(7, 8)], 1, [30, 31], [[30, 31, 46]]⟩,
  ⟨[], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(7, 8)], 2, [0, 4], [[0, 2, 5], [4, 5, 47]]⟩,
  ⟨[], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(2, 9)], 2, [6, 9], [[6, 7, 10], [9, 10, 44]]⟩,
  ⟨[(5, 9), (7, 10)], 2, [27], [[27, 29, 30]]⟩,
  ⟨[(6, 9)], 1, [14, 15], [[14, 15, 39]]⟩,
  ⟨[(1, 10)], 2, [13, 16], [[13, 14, 17], [16, 17, 20]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [8, 11], [[11, 12, 15], [8, 9, 12]]⟩,
  ⟨[(0, 8), (1, 2), (2, 5), (3, 9), (4, 10), (6, 7), (7, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[600393, 17115465, 18761, 8590534985, 2173257, 585, 574957897, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [9], [], [8], [], [], [6, 8], [], [1], [], [], [0, 1], [], [2], [], [], [2, 3], [], [], [20], [], [], [27], [], [23, 27], [], [5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [20, 26], [], [19], [20, 25, 26], [21, 23, 27], [0, 1, 2, 3, 4, 6, 7, 8, 14, 15, 16, 17, 18, 19, 20, 24, 25, 26], [2, 3, 16], [0, 1, 4], [18, 19], [0, 1, 2, 3, 4, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 6, 7, 8, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 15, 16], [6, 7, 8], [0, 1, 2, 3, 4, 6, 7, 8, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [9, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2271


open D2271
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2271
namespace Bench.D2589
namespace D2589
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 12), (1, 15), (1, 20), (2, 3), (2, 15), (2, 19), (3, 4), (3, 19), (4, 5), (4, 16), (4, 19), (5, 6), (5, 16), (5, 17), (6, 7), (6, 17), (7, 8), (7, 14), (7, 17), (7, 18), (8, 9), (8, 18), (9, 10), (9, 13), (9, 18), (10, 11), (10, 13), (11, 13), (11, 20), (12, 13), (12, 15), (12, 16), (12, 20), (13, 14), (13, 16), (13, 18), (13, 20), (14, 16), (14, 17), (14, 18), (15, 16), (15, 19), (16, 17), (16, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 36, 40], [[33, 36, 40]]⟩,
  ⟨[(1, 2)], 1, [4, 6], [[4, 6, 36]]⟩,
  ⟨[(0, 3)], 1, [35, 38], [[33, 35, 38]]⟩,
  ⟨[(2, 4)], 2, [5, 44], [[4, 5, 34], [34, 35, 44]]⟩,
  ⟨[], 1, [45, 47], [[44, 45, 47]]⟩,
  ⟨[(4, 5)], 1, [8, 9], [[8, 9, 45]]⟩,
  ⟨[], 1, [7, 11], [[7, 9, 11]]⟩,
  ⟨[(4, 6)], 2, [10, 13], [[10, 11, 14], [13, 14, 47]]⟩,
  ⟨[(3, 6), (5, 7)], 2, [3], [[3, 5, 8]]⟩,
  ⟨[(1, 6)], 1, [31, 32], [[31, 32, 40]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(0, 6)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(2, 6)], 1, [37, 41], [[37, 38, 41]]⟩,
  ⟨[], 1, [42, 46], [[41, 42, 46]]⟩,
  ⟨[(5, 7)], 2, [12, 17], [[12, 13, 16], [16, 17, 46]]⟩,
  ⟨[], 1, [15, 19], [[15, 17, 19]]⟩,
  ⟨[(5, 8)], 2, [18, 21], [[18, 19, 22], [21, 22, 42]]⟩,
  ⟨[(6, 8)], 2, [23, 39], [[37, 39, 43], [21, 23, 43]]⟩,
  ⟨[(0, 9)], 1, [29, 30], [[29, 30, 31]]⟩,
  ⟨[(0, 9)], 2, [26, 28], [[27, 28, 39], [26, 27, 30]]⟩,
  ⟨[(8, 9)], 2, [20, 24], [[24, 25, 28], [20, 23, 25]]⟩,
  ⟨[(0, 2), (2, 4), (4, 7), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 152343689, 2397321, 33, 9353, 136329, 8688777, 521, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [14], [], [17], [], [], [20], [], [], [18, 20], [], [10], [], [], [9], [], [], [7, 9], [], [], [1], [], [], [0, 1], [], [3], [3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25], [23], [17, 18, 19, 20, 21, 22, 23, 24], [14, 26], [0, 1, 2, 5, 6], [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13], [0, 1, 2], [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [7, 8, 9, 10, 11, 12], [7, 8, 9], [6], [17, 18, 19, 20, 21, 22], [17, 21], [10, 11], [18, 19, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2589


open D2589
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2589
namespace Bench.D2651
namespace D2651
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 13), (1, 18), (2, 3), (2, 13), (3, 4), (3, 12), (3, 13), (4, 5), (4, 12), (5, 6), (5, 12), (5, 19), (6, 7), (6, 19), (7, 8), (7, 16), (7, 19), (8, 9), (8, 16), (8, 17), (9, 10), (9, 17), (10, 11), (10, 14), (10, 17), (10, 20), (11, 18), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 19), (13, 15), (13, 18), (14, 15), (14, 17), (14, 20), (15, 18), (15, 20), (16, 17), (16, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 30], [[1, 2, 30]]⟩,
  ⟨[], 1, [31, 47], [[30, 31, 47]]⟩,
  ⟨[], 1, [43, 44], [[43, 44, 47]]⟩,
  ⟨[(0, 3)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(2, 3)], 2, [4, 38], [[4, 5, 39], [38, 39, 43]]⟩,
  ⟨[(0, 4)], 1, [40, 42], [[40, 42, 44]]⟩,
  ⟨[(0, 5)], 2, [32, 33], [[32, 34, 38], [33, 34, 40]]⟩,
  ⟨[(0, 4), (1, 5)], 2, [26, 27], [[26, 29, 31], [27, 29, 42]]⟩,
  ⟨[(1, 4)], 2, [28, 36], [[33, 36, 41], [27, 28, 41]]⟩,
  ⟨[], 1, [35, 45], [[35, 36, 45]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 45]]⟩,
  ⟨[(4, 6)], 2, [21, 24], [[21, 23, 25], [24, 25, 28]]⟩,
  ⟨[(4, 7)], 1, [18, 19], [[18, 19, 22]]⟩,
  ⟨[(5, 7)], 2, [20, 37], [[35, 37, 46], [19, 20, 46]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 37]]⟩,
  ⟨[(7, 8)], 2, [13, 16], [[13, 15, 17], [16, 17, 20]]⟩,
  ⟨[(3, 9)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(0, 9)], 2, [6, 9], [[6, 7, 10], [9, 10, 32]]⟩,
  ⟨[(7, 9)], 2, [8, 11], [[8, 9, 12], [11, 12, 14]]⟩,
  ⟨[(0, 2), (1, 2), (2, 7), (3, 9), (4, 10), (5, 8), (6, 9), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 17, 153430345, 17179869769, 600393, 8726857, 4, 35145, 556083529],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [24], [], [4], [], [], [2, 4], [], [0], [], [0, 1], [], [], [5], [], [], [5, 6], [], [10], [], [], [11], [], [], [11, 12], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [17], [2, 3, 4], [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [], [0, 1, 5, 6, 7, 8, 9], [0, 1, 5, 6, 7, 8, 9, 10, 13, 14], [0, 1, 7], [2, 3, 4, 19], [22, 24], [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20], [11, 12, 16], [18], [2, 3, 4, 19, 22, 23, 24], [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21], [10, 13], [5, 6, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2651


open D2651
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2651
namespace Bench.D2652
namespace D2652
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 15), (1, 18), (2, 3), (2, 15), (2, 17), (3, 4), (3, 17), (3, 20), (4, 5), (4, 13), (4, 20), (5, 6), (5, 13), (6, 7), (6, 13), (6, 16), (7, 8), (7, 16), (8, 9), (8, 12), (8, 16), (9, 10), (9, 12), (10, 11), (10, 12), (10, 19), (11, 18), (11, 19), (12, 16), (12, 19), (13, 14), (13, 16), (13, 20), (14, 15), (14, 16), (14, 17), (14, 20), (15, 16), (15, 17), (15, 18), (16, 18), (16, 19), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [37, 38, 41], [[37, 38, 41]]⟩,
  ⟨[(1, 2)], 1, [34, 35], [[34, 35, 38]]⟩,
  ⟨[(0, 3)], 1, [39, 42], [[37, 39, 42]]⟩,
  ⟨[(2, 4)], 2, [36, 46], [[34, 36, 40], [39, 40, 46]]⟩,
  ⟨[(2, 4)], 1, [7, 8], [[7, 8, 42]]⟩,
  ⟨[(2, 4)], 2, [6, 11], [[10, 11, 46], [6, 8, 10]]⟩,
  ⟨[(1, 5)], 1, [43, 44], [[41, 43, 44]]⟩,
  ⟨[(2, 6)], 2, [3, 5], [[3, 4, 7], [4, 5, 43]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [30], [[1, 2, 30]]⟩,
  ⟨[(2, 6)], 2, [31, 45], [[30, 31, 47], [44, 45, 47]]⟩,
  ⟨[(1, 6), (3, 7)], 2, [9, 13], [[9, 11, 14], [13, 14, 36]]⟩,
  ⟨[], 1, [12, 16], [[12, 13, 16]]⟩,
  ⟨[(0, 7)], 2, [15, 19], [[15, 16, 18], [18, 19, 35]]⟩,
  ⟨[(1, 8)], 1, [27, 29], [[27, 29, 31]]⟩,
  ⟨[(3, 8)], 2, [28, 32], [[28, 29, 33], [32, 33, 45]]⟩,
  ⟨[(8, 9)], 1, [25, 26], [[25, 26, 28]]⟩,
  ⟨[(8, 9)], 2, [22, 24], [[22, 23, 26], [23, 24, 32]]⟩,
  ⟨[(1, 9)], 2, [17, 20], [[20, 21, 24], [17, 19, 21]]⟩,
  ⟨[(0, 2), (1, 5), (2, 4), (3, 6), (5, 7), (6, 9), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9605705, 8777, 17179877961, 17, 561737, 265, 4, 575836745, 2121],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [16], [], [17], [], [], [21], [], [], [], [11], [], [10], [], [8, 10], [], [], [1], [], [], [0, 1], [], [2], [], [2, 4], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [7], [0, 1, 3], [2, 4, 5], [], [8, 9, 10], [11, 12], [11, 12, 17, 20, 21, 22, 23, 24, 25], [8, 9, 10, 26], [11, 12, 20, 21, 23, 24], [11, 12, 23], [8, 9, 10, 11, 12, 17, 20, 21, 22, 23, 24, 25, 26, 27], [17, 22], [16, 18], [8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6], [20, 21], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2652


open D2652
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2652
namespace Bench.D2653
namespace D2653
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 16), (1, 2), (1, 16), (1, 20), (2, 3), (2, 15), (2, 20), (3, 4), (3, 15), (3, 18), (4, 5), (4, 18), (5, 6), (5, 17), (5, 18), (6, 7), (6, 17), (7, 8), (7, 12), (7, 17), (8, 9), (8, 12), (8, 19), (9, 10), (9, 19), (10, 11), (10, 14), (10, 19), (11, 14), (11, 16), (12, 17), (12, 18), (12, 19), (13, 14), (13, 15), (13, 16), (13, 18), (13, 20), (14, 16), (14, 18), (14, 19), (15, 18), (15, 20), (16, 20), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 38, 43], [[36, 38, 43]]⟩,
  ⟨[(1, 2)], 1, [35, 41], [[35, 38, 41]]⟩,
  ⟨[(0, 3)], 1, [39, 44], [[36, 39, 44]]⟩,
  ⟨[(2, 4)], 2, [40, 45], [[35, 37, 40], [37, 39, 45]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 45]]⟩,
  ⟨[(4, 5)], 1, [0, 2], [[0, 2, 4]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(3, 5)], 2, [30], [[30, 31, 40]]⟩,
  ⟨[(2, 5)], 2, [3, 7], [[3, 5, 8], [7, 8, 44]]⟩,
  ⟨[(0, 5)], 1, [42, 47], [[41, 42, 47]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 47]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 34]]⟩,
  ⟨[], 1, [22, 26], [[22, 24, 26]]⟩,
  ⟨[(5, 8)], 2, [25, 28], [[25, 26, 29], [28, 29, 42]]⟩,
  ⟨[(0, 8), (1, 9)], 2, [6, 11], [[6, 7, 10], [10, 11, 43]]⟩,
  ⟨[(1, 8), (2, 9)], 2, [27], [[27, 28, 30]]⟩,
  ⟨[(2, 8)], 1, [9, 13], [[9, 11, 13]]⟩,
  ⟨[], 1, [12, 16], [[12, 13, 16]]⟩,
  ⟨[(6, 9)], 2, [15, 32], [[32, 33, 46], [15, 16, 46]]⟩,
  ⟨[(7, 9)], 2, [19, 21], [[19, 20, 23], [20, 21, 32]]⟩,
  ⟨[(7, 9)], 2, [14, 17], [[17, 18, 21], [14, 15, 18]]⟩,
  ⟨[(0, 3), (1, 4), (2, 4), (3, 8), (4, 6), (5, 9), (6, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1200713, 34666598985, 306860617, 137, 4, 37449, 2121, 17453641, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [21], [], [], [], [17], [], [9], [], [], [7], [], [], [6, 7], [], [1], [], [], [0, 1], [], [2], [], [], [13], [], [], [11, 13], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27], [0, 1, 3], [0, 1, 3, 4, 5, 6, 7], [2, 14], [], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 26], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16], [11, 12, 13], [9, 10], [17, 18], [21, 22], [5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 14, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2653


open D2653
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2653
namespace Bench.D2697
namespace D2697
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 14), (1, 20), (2, 3), (2, 14), (3, 4), (3, 14), (3, 18), (4, 5), (4, 18), (5, 6), (5, 15), (5, 18), (6, 7), (6, 12), (6, 15), (7, 8), (7, 12), (8, 9), (8, 12), (8, 17), (9, 10), (9, 16), (9, 17), (10, 11), (10, 16), (10, 19), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 17), (13, 14), (13, 16), (13, 17), (13, 19), (14, 15), (14, 18), (14, 19), (14, 20), (15, 18), (16, 17), (16, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 47], [[30, 31, 47]]⟩,
  ⟨[], 1, [42, 43], [[42, 43, 47]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 43], [0, 2, 5]]⟩,
  ⟨[(0, 3)], 1, [36, 39], [[36, 39, 42]]⟩,
  ⟨[(3, 4)], 1, [32, 33], [[32, 33, 36]]⟩,
  ⟨[(4, 5)], 1, [35, 38], [[32, 35, 38]]⟩,
  ⟨[(3, 5)], 2, [45, 46], [[37, 39, 46], [37, 38, 45]]⟩,
  ⟨[(1, 5)], 2, [27, 28], [[27, 29, 30], [28, 29, 46]]⟩,
  ⟨[(1, 5)], 2, [24, 26], [[25, 26, 45], [24, 25, 28]]⟩,
  ⟨[(3, 5)], 2, [21, 22], [[22, 23, 35], [21, 23, 26]]⟩,
  ⟨[], 1, [19, 20], [[19, 20, 22]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 20]]⟩,
  ⟨[(4, 7)], 2, [18, 40], [[17, 18, 34], [33, 34, 40]]⟩,
  ⟨[(7, 8)], 1, [13, 14], [[13, 14, 18]]⟩,
  ⟨[(7, 8)], 2, [15, 41], [[14, 15, 44], [40, 41, 44]]⟩,
  ⟨[(8, 9)], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(8, 9)], 2, [8, 9], [[9, 10, 41], [8, 10, 12]]⟩,
  ⟨[(0, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 2), (1, 9), (2, 10), (3, 10), (4, 8), (5, 7), (6, 8), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[141641, 4295108937, 17, 18761, 36251977, 8989001, 1097, 556345673, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [24], [], [0], [], [0, 1], [], [], [3], [], [], [3, 4], [], [], [7], [], [10], [], [10, 11], [], [], [], [13], [], [15], [], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [7, 8], [10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 21], [10, 11, 12, 13, 14, 19, 20], [10, 11, 12, 20], [10, 11, 12, 13, 14, 15, 17, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6], [0, 1, 2], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22], [23, 24], [3, 4, 5], [13, 14], [15, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2697


open D2697
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2697
namespace Bench.D2797
namespace D2797
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 14), (1, 2), (1, 12), (1, 14), (1, 18), (2, 3), (2, 12), (2, 21), (3, 4), (3, 21), (4, 5), (4, 20), (4, 21), (5, 6), (5, 17), (5, 18), (5, 20), (6, 7), (6, 17), (7, 8), (7, 16), (7, 17), (8, 9), (8, 15), (8, 16), (9, 10), (9, 15), (9, 19), (10, 11), (10, 13), (10, 19), (11, 13), (11, 14), (12, 18), (12, 20), (12, 21), (13, 14), (13, 18), (13, 19), (14, 18), (15, 16), (15, 18), (15, 19), (16, 17), (16, 18), (17, 18), (18, 19), (18, 20), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [27, 29, 32], [[27, 29, 32]]⟩,
  ⟨[], 1, [31, 40], [[31, 32, 40]]⟩,
  ⟨[(1, 3)], 1, [28, 44], [[28, 29, 44]]⟩,
  ⟨[(1, 3)], 2, [39, 43], [[39, 40, 48], [43, 44, 48]]⟩,
  ⟨[], 1, [42, 46], [[42, 43, 46]]⟩,
  ⟨[(1, 5)], 2, [24, 26], [[25, 26, 42], [24, 25, 28]]⟩,
  ⟨[(3, 5)], 1, [38, 41], [[38, 39, 41]]⟩,
  ⟨[(5, 6)], 1, [33, 34], [[33, 34, 38]]⟩,
  ⟨[], 1, [2], [[1, 2, 34]]⟩,
  ⟨[(5, 6)], 2, [0, 6], [[5, 6, 41], [0, 2, 5]]⟩,
  ⟨[(1, 7)], 1, [45, 47], [[45, 46, 47]]⟩,
  ⟨[(3, 8)], 2, [21, 23], [[22, 23, 45], [21, 22, 26]]⟩,
  ⟨[], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[(3, 8)], 2, [15, 17], [[16, 17, 47], [15, 16, 20]]⟩,
  ⟨[(1, 9)], 1, [4, 35], [[4, 6, 35]]⟩,
  ⟨[(1, 9)], 2, [18, 36], [[35, 36, 49], [17, 18, 49]]⟩,
  ⟨[(9, 10)], 1, [12, 13], [[12, 13, 18]]⟩,
  ⟨[(9, 10)], 2, [14, 37], [[36, 37, 50], [13, 14, 50]]⟩,
  ⟨[(2, 10), (5, 11)], 2, [30], [[30, 31, 33]]⟩,
  ⟨[(1, 9), (5, 10)], 2, [3, 9], [[8, 9, 37], [3, 4, 8]]⟩,
  ⟨[(2, 9)], 2, [7, 10], [[10, 11, 14], [7, 9, 11]]⟩,
  ⟨[(0, 6), (1, 2), (2, 9), (3, 10), (4, 9), (5, 8), (6, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 2301138057, 4, 36213897, 4756617, 70793, 65, 556307593, 9353, 521],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [18], [], [], [3], [], [], [1], [], [], [0, 1], [], [], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10], [7], [], [12], [], [], [12, 13], [], [], [15], [], [23], [], [], [], [29], [4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [10], [0, 1, 2, 3, 5, 6], [2, 3], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24, 25, 26, 27, 28, 29], [28, 29], [17, 18], [15, 22], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 24], [23, 27], [12, 13, 14], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24, 26, 27], [0, 1, 2, 3, 5, 6, 8, 10], [0, 1, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2797


open D2797
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2797
namespace Bench.D2821
namespace D2821
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 12), (1, 20), (2, 3), (2, 12), (3, 4), (3, 12), (3, 15), (4, 5), (4, 15), (5, 6), (5, 14), (5, 15), (6, 7), (6, 13), (6, 14), (7, 8), (7, 13), (7, 17), (8, 9), (8, 16), (8, 17), (9, 10), (9, 16), (9, 19), (10, 11), (10, 18), (10, 19), (11, 18), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (12, 20), (13, 14), (13, 17), (14, 15), (16, 17), (16, 19), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[], 1, [31, 47], [[31, 32, 47]]⟩,
  ⟨[], 1, [38, 40], [[38, 40, 47]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[0, 2, 5], [4, 5, 40]]⟩,
  ⟨[(1, 3)], 1, [28, 29], [[28, 29, 31]]⟩,
  ⟨[(0, 3)], 2, [30, 39], [[38, 39, 46], [29, 30, 46]]⟩,
  ⟨[], 1, [36, 45], [[36, 39, 45]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 45]]⟩,
  ⟨[(5, 6)], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[(4, 6)], 2, [24, 37], [[36, 37, 44], [23, 24, 44]]⟩,
  ⟨[(3, 6), (5, 7)], 2, [25], [[25, 27, 30]]⟩,
  ⟨[(3, 6)], 1, [19, 21], [[19, 21, 24]]⟩,
  ⟨[(5, 6)], 2, [20, 33], [[20, 21, 42], [33, 37, 42]]⟩,
  ⟨[(6, 7)], 1, [16, 17], [[16, 17, 20]]⟩,
  ⟨[(6, 7)], 2, [18, 34], [[33, 34, 41], [17, 18, 41]]⟩,
  ⟨[], 1, [35, 43], [[34, 35, 43]]⟩,
  ⟨[(7, 8)], 2, [13, 15], [[13, 14, 18], [14, 15, 43]]⟩,
  ⟨[(7, 9)], 1, [9, 10], [[9, 10, 35]]⟩,
  ⟨[(7, 9)], 2, [8, 11], [[11, 12, 15], [8, 10, 12]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(0, 2), (1, 9), (2, 10), (3, 9), (4, 7), (5, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 141641, 18761, 1097, 8989001, 2173257, 575220041, 139012425, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [23], [], [1], [], [0, 1], [], [], [3], [], [], [2, 3], [], [], [5], [], [10], [], [], [], [13], [], [17], [], [], [], [14], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 6, 7], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19], [23, 24], [5, 9], [10, 11], [2, 3, 6], [13, 16], [17, 18], [14, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2821


open D2821
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2821
noncomputable def D2271seed1_0 := weave 18 Bench.D2271.init Bench.D2589.init
noncomputable def D2271seed1_1 := weave 18 Bench.D2651.init Bench.D2652.init
noncomputable def D2271seed1_2 := weave 18 Bench.D2653.init Bench.D2697.init
noncomputable def D2271seed1_3 := weave 18 Bench.D2797.init Bench.D2821.init
noncomputable def D2271seed2_0 := weave 19 D2271seed1_0 D2271seed1_1
noncomputable def D2271seed2_1 := weave 19 D2271seed1_2 D2271seed1_3
noncomputable def D2271seed3_0 := weave 20 D2271seed2_0 D2271seed2_1
theorem D2271v0 : Verified Wide12x3.dims Wide12x3.wires D2271seed3_0 0 D2271seed3_0 := start _ _ _
theorem D2271ck9 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 9 D2271seed3_0 = true := by decide +kernel
theorem D2271v9 : Verified Wide12x3.dims Wide12x3.wires D2271seed3_0 9 (validMask Wide12x3.dims) := chunk_verified (n:=9) Wide12x3.good Wide12x3.perm D2271v0 D2271ck9
theorem D2271split3_0 : Full Wide12x2.dims Wide12x2.wires D2271seed2_0 9 ∧ Full Wide12x2.dims Wide12x2.wires D2271seed2_1 9 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D2271v9
theorem D2271split2_0 : Full Wide12x1.dims Wide12x1.wires D2271seed1_0 9 ∧ Full Wide12x1.dims Wide12x1.wires D2271seed1_1 9 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2271split3_0.1
theorem D2271split2_1 : Full Wide12x1.dims Wide12x1.wires D2271seed1_2 9 ∧ Full Wide12x1.dims Wide12x1.wires D2271seed1_3 9 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2271split3_0.2
theorem D2271split1_0 : Full gs net Bench.D2271.init 9 ∧ Full gs net Bench.D2589.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2271split2_0.1
theorem D2271split1_1 : Full gs net Bench.D2651.init 9 ∧ Full gs net Bench.D2652.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2271split2_0.2
theorem D2271split1_2 : Full gs net Bench.D2653.init 9 ∧ Full gs net Bench.D2697.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2271split2_1.1
theorem D2271split1_3 : Full gs net Bench.D2797.init 9 ∧ Full gs net Bench.D2821.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2271split2_1.2
theorem Bench.D2271.result : Certified Bench.D2271.D2271.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2271.program_ok routing D2271split1_0.1
#print axioms Bench.D2271.result
theorem Bench.D2589.result : Certified Bench.D2589.D2589.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2589.program_ok routing D2271split1_0.2
#print axioms Bench.D2589.result
theorem Bench.D2651.result : Certified Bench.D2651.D2651.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2651.program_ok routing D2271split1_1.1
#print axioms Bench.D2651.result
theorem Bench.D2652.result : Certified Bench.D2652.D2652.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2652.program_ok routing D2271split1_1.2
#print axioms Bench.D2652.result
theorem Bench.D2653.result : Certified Bench.D2653.D2653.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2653.program_ok routing D2271split1_2.1
#print axioms Bench.D2653.result
theorem Bench.D2697.result : Certified Bench.D2697.D2697.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2697.program_ok routing D2271split1_2.2
#print axioms Bench.D2697.result
theorem Bench.D2797.result : Certified Bench.D2797.D2797.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2797.program_ok routing D2271split1_3.1
#print axioms Bench.D2797.result
theorem Bench.D2821.result : Certified Bench.D2821.D2821.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2821.program_ok routing D2271split1_3.2
#print axioms Bench.D2821.result
