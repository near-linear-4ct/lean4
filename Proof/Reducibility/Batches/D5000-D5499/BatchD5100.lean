import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D5100
namespace D5100
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (0, 17), (0, 20), (1, 2), (1, 13), (2, 3), (2, 12), (2, 13), (3, 4), (3, 12), (4, 5), (4, 12), (4, 14), (5, 6), (5, 14), (5, 19), (6, 7), (6, 19), (7, 8), (7, 15), (7, 19), (8, 9), (8, 15), (8, 16), (9, 10), (9, 16), (9, 18), (10, 11), (10, 18), (10, 20), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 17), (14, 15), (14, 19), (15, 16), (15, 19), (16, 17), (16, 18), (17, 18), (17, 20), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [45, 46, 47], [[45, 46, 47]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 47]]⟩,
  ⟨[(2, 3)], 1, [26, 28], [[26, 28, 30]]⟩,
  ⟨[(0, 3)], 2, [27, 43], [[43, 44, 45], [27, 28, 44]]⟩,
  ⟨[(3, 4)], 1, [23, 25], [[23, 25, 27]]⟩,
  ⟨[], 1, [24, 41], [[24, 25, 41]]⟩,
  ⟨[(5, 6)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[(5, 7)], 1, [35, 36], [[35, 36, 41]]⟩,
  ⟨[(7, 8)], 1, [34, 39], [[34, 35, 39]]⟩,
  ⟨[(5, 8)], 2, [22, 40], [[21, 22, 42], [39, 40, 42]]⟩,
  ⟨[(3, 8), (7, 9)], 2, [37], [[36, 37, 43]]⟩,
  ⟨[(2, 8)], 1, [29, 32], [[29, 31, 32]]⟩,
  ⟨[], 1, [4], [[1, 4, 32]]⟩,
  ⟨[(1, 8)], 2, [3], [[3, 4, 46]]⟩,
  ⟨[(5, 8)], 1, [13, 14], [[13, 14, 34]]⟩,
  ⟨[(7, 8)], 2, [12, 17], [[12, 14, 16], [16, 17, 40]]⟩,
  ⟨[(3, 8)], 2, [15, 18], [[18, 19, 22], [15, 17, 19]]⟩,
  ⟨[(2, 8), (5, 9)], 2, [2, 33], [[33, 37, 38], [2, 3, 38]]⟩,
  ⟨[], 1, [8, 9], [[8, 9, 33]]⟩,
  ⟨[(8, 9)], 2, [0, 5], [[0, 2, 6], [5, 6, 9]]⟩,
  ⟨[(7, 9), (8, 10)], 2, [7, 10], [[7, 8, 11], [10, 11, 13]]⟩,
  ⟨[(0, 7), (1, 8), (2, 9), (3, 10), (4, 10), (5, 9), (6, 9), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[289, 4, 17569, 2397345, 34903201, 8, 278172833, 136353, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [2], [], [], [2, 3], [], [0], [], [0, 1], [], [], [9], [], [], [8], [], [], [7, 8], [], [20], [], [], [22], [], [], [25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4], [0, 1, 11], [0, 1, 7, 8, 9, 10, 11, 16, 17, 18], [0, 1, 7, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21], [2, 3, 4, 5, 6], [6], [7, 8, 9, 10, 16, 17], [9, 10], [20, 21], [7, 8, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21], [22, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5100


open D5100
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5100
namespace Bench.D5103
namespace D5103
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 14), (1, 18), (2, 3), (2, 13), (2, 14), (3, 4), (3, 13), (4, 5), (4, 12), (4, 13), (5, 6), (5, 12), (6, 7), (6, 12), (6, 17), (6, 20), (7, 8), (7, 20), (8, 9), (8, 19), (8, 20), (9, 10), (9, 16), (9, 19), (10, 11), (10, 15), (10, 16), (11, 15), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (14, 15), (14, 18), (15, 16), (15, 18), (16, 17), (16, 19), (17, 19), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [22, 23, 27], [[22, 23, 27]]⟩,
  ⟨[], 1, [26, 44], [[26, 27, 44]]⟩,
  ⟨[(1, 3)], 1, [24, 47], [[23, 24, 47]]⟩,
  ⟨[(1, 3)], 2, [43, 46], [[45, 46, 47], [43, 44, 45]]⟩,
  ⟨[(3, 4)], 1, [36, 37], [[36, 37, 43]]⟩,
  ⟨[(4, 5)], 1, [35, 41], [[35, 36, 41]]⟩,
  ⟨[(2, 5)], 2, [25, 29], [[29, 30, 41], [25, 26, 30]]⟩,
  ⟨[(3, 5), (4, 6)], 2, [17, 19], [[18, 19, 46], [17, 18, 37]]⟩,
  ⟨[(1, 5)], 2, [16, 20], [[20, 21, 24], [16, 19, 21]]⟩,
  ⟨[(2, 6)], 1, [34, 39], [[34, 35, 39]]⟩,
  ⟨[], 1, [40, 42], [[39, 40, 42]]⟩,
  ⟨[(4, 7)], 2, [28, 32], [[31, 32, 42], [28, 29, 31]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(4, 7)], 2, [0, 4], [[4, 5, 40], [0, 2, 5]]⟩,
  ⟨[], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(6, 8)], 2, [7, 33], [[33, 34, 38], [7, 8, 38]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 33]]⟩,
  ⟨[(1, 10)], 2, [11, 14], [[11, 12, 15], [14, 15, 17]]⟩,
  ⟨[(1, 9), (8, 10)], 2, [6, 9], [[9, 10, 13], [6, 7, 10]]⟩,
  ⟨[(0, 7), (1, 6), (2, 9), (3, 10), (4, 6), (5, 8), (6, 8), (7, 9), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 137, 17, 575752777, 72436297, 281161, 4, 9521737, 543305],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [9], [], [], [7], [], [1], [], [], [0, 1], [], [2], [], [2, 3], [], [], [], [16], [], [], [15, 16], [], [], [27], [], [], [20], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 4], [0, 1, 4, 5, 6, 7], [2, 3, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27], [2, 3, 18], [6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [8, 9], [19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [15, 16, 17, 23, 24, 25, 26, 27], [26, 27], [15, 16, 17, 23, 25], [17], [15, 16, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5103


open D5103
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5103
namespace Bench.D5106
namespace D5106
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 13), (1, 14), (1, 18), (2, 3), (2, 13), (3, 4), (3, 12), (3, 13), (4, 5), (4, 12), (5, 6), (5, 12), (5, 17), (6, 7), (6, 17), (6, 19), (7, 8), (7, 19), (8, 9), (8, 16), (8, 19), (9, 10), (9, 15), (9, 16), (9, 20), (10, 11), (10, 20), (11, 18), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (14, 15), (14, 18), (15, 16), (15, 18), (15, 20), (16, 17), (16, 19), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[(0, 2)], 1, [32, 47], [[31, 32, 47]]⟩,
  ⟨[(0, 3)], 1, [5, 40], [[5, 6, 40]]⟩,
  ⟨[(0, 3)], 2, [39, 43], [[42, 43, 47], [39, 40, 42]]⟩,
  ⟨[(3, 4)], 1, [34, 35], [[34, 35, 39]]⟩,
  ⟨[], 1, [36, 41], [[35, 36, 41]]⟩,
  ⟨[(3, 5)], 2, [27, 28], [[26, 28, 43], [26, 27, 41]]⟩,
  ⟨[(2, 5)], 2, [25, 29], [[25, 28, 30], [29, 30, 32]]⟩,
  ⟨[(0, 5), (4, 6)], 2, [4, 33], [[4, 5, 38], [33, 34, 38]]⟩,
  ⟨[], 1, [10, 11], [[10, 11, 33]]⟩,
  ⟨[(5, 6)], 2, [3, 7], [[3, 4, 8], [7, 8, 11]]⟩,
  ⟨[(3, 7)], 1, [37, 44], [[36, 37, 44]]⟩,
  ⟨[(7, 8)], 1, [15, 16], [[15, 16, 37]]⟩,
  ⟨[(5, 9)], 2, [9, 12], [[9, 10, 13], [12, 13, 15]]⟩,
  ⟨[(5, 9)], 1, [14, 18], [[14, 16, 18]]⟩,
  ⟨[(7, 9)], 2, [19, 45], [[18, 19, 46], [44, 45, 46]]⟩,
  ⟨[(2, 9)], 2, [22, 24], [[22, 23, 27], [23, 24, 45]]⟩,
  ⟨[(2, 9)], 2, [17, 20], [[17, 19, 21], [20, 21, 24]]⟩,
  ⟨[(0, 1), (1, 6), (2, 3), (3, 8), (4, 5), (5, 7), (6, 9), (7, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1161, 17, 33, 72503945, 9589385, 70281, 4, 545417, 273830537],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [26], [], [11], [], [], [11, 12], [], [7], [], [7, 8], [], [], [6], [], [], [0], [], [], [0, 1], [], [], [2], [], [], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [16, 17], [11, 12, 13], [11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19, 20], [0, 1, 3, 4, 5, 6, 7, 8, 9, 10], [7, 8, 9], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21], [24, 26], [2, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 23, 24, 26], [18], [0, 1, 3, 4, 5, 6], [0, 1, 3], [4, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5106


open D5106
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5106
namespace Bench.D5111
namespace D5111
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 14), (0, 17), (1, 2), (1, 17), (1, 19), (2, 3), (2, 19), (3, 4), (3, 13), (3, 19), (4, 5), (4, 12), (4, 13), (5, 6), (5, 12), (6, 7), (6, 12), (6, 15), (7, 8), (7, 15), (7, 20), (8, 9), (8, 20), (9, 10), (9, 18), (9, 20), (10, 11), (10, 18), (11, 14), (11, 16), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 17), (13, 19), (14, 16), (14, 17), (15, 16), (15, 20), (16, 18), (16, 20), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 39, 46], [[38, 39, 46]]⟩,
  ⟨[(1, 2)], 1, [10, 11], [[10, 11, 39]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 11]]⟩,
  ⟨[(1, 3)], 2, [4, 5], [[4, 6, 8], [5, 6, 46]]⟩,
  ⟨[(0, 4)], 1, [33, 37], [[33, 37, 38]]⟩,
  ⟨[(2, 5)], 2, [9, 13], [[13, 14, 33], [9, 10, 14]]⟩,
  ⟨[(2, 5)], 1, [34, 41], [[34, 37, 41]]⟩,
  ⟨[(5, 6)], 1, [36, 40], [[34, 36, 40]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 40]]⟩,
  ⟨[(7, 8)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(5, 7)], 2, [3], [[2, 3, 41]]⟩,
  ⟨[(0, 6)], 2, [0], [[0, 3, 5]]⟩,
  ⟨[(5, 6)], 1, [32, 44], [[31, 32, 44]]⟩,
  ⟨[], 1, [45, 47], [[44, 45, 47]]⟩,
  ⟨[(0, 8)], 2, [35, 43], [[42, 43, 45], [35, 36, 42]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 43]]⟩,
  ⟨[(7, 9)], 2, [17, 18], [[17, 19, 21], [18, 19, 35]]⟩,
  ⟨[(2, 8)], 2, [12, 15], [[12, 13, 16], [15, 16, 18]]⟩,
  ⟨[(7, 9)], 1, [20, 24], [[20, 22, 24]]⟩,
  ⟨[(0, 9)], 2, [23, 26], [[23, 24, 27], [26, 27, 47]]⟩,
  ⟨[(6, 9)], 2, [25, 28], [[25, 26, 29], [28, 29, 32]]⟩,
  ⟨[(0, 5), (1, 3), (2, 3), (3, 4), (4, 8), (5, 7), (6, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[8849, 1169, 4, 561809, 2459079313, 8, 76714641, 65, 4362897],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [14], [], [], [23], [], [], [23, 25], [], [], [21], [], [5], [], [5, 6], [], [], [7], [], [], [4], [], [], [2, 4], [], [0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [0, 1], [20, 21], [14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [14, 20, 21, 22, 23, 24, 25, 26, 27], [14, 23, 24, 25, 26, 27], [23, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [15], [0, 1, 2, 3, 4, 7, 9, 10, 12, 13], [7, 9], [0, 1, 13], [0, 1, 2, 3, 4, 12, 13], [14, 24], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5111


open D5111
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5111
namespace Bench.D5152
namespace D5152
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 12), (0, 16), (1, 2), (1, 12), (2, 3), (2, 12), (2, 13), (3, 4), (3, 13), (4, 5), (4, 13), (4, 14), (5, 6), (5, 14), (5, 18), (6, 7), (6, 18), (7, 8), (7, 18), (7, 19), (8, 9), (8, 19), (9, 10), (9, 17), (9, 19), (10, 11), (10, 16), (10, 17), (11, 16), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (14, 15), (14, 18), (15, 17), (15, 18), (15, 19), (16, 17), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 30], [[1, 3, 30]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 30]]⟩,
  ⟨[], 1, [29, 42], [[28, 29, 42]]⟩,
  ⟨[(0, 2)], 2, [2, 35], [[2, 3, 34], [34, 35, 42]]⟩,
  ⟨[], 1, [33, 39], [[33, 35, 39]]⟩,
  ⟨[], 1, [41, 43], [[39, 41, 43]]⟩,
  ⟨[(0, 4)], 2, [24, 26], [[24, 25, 29], [25, 26, 43]]⟩,
  ⟨[(3, 5)], 1, [32, 37], [[32, 33, 37]]⟩,
  ⟨[(5, 6)], 1, [31, 36], [[31, 32, 36]]⟩,
  ⟨[(6, 7)], 1, [7, 8], [[7, 8, 31]]⟩,
  ⟨[(2, 8)], 2, [0, 4], [[4, 5, 7], [0, 2, 5]]⟩,
  ⟨[(0, 7), (5, 8)], 2, [38, 44], [[40, 41, 44], [37, 38, 40]]⟩,
  ⟨[(6, 8)], 1, [12, 13], [[12, 13, 36]]⟩,
  ⟨[(7, 8)], 2, [11, 16], [[11, 13, 15], [15, 16, 38]]⟩,
  ⟨[(2, 8), (7, 9)], 2, [6, 9], [[9, 10, 12], [6, 8, 10]]⟩,
  ⟨[(3, 9)], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[(6, 9)], 2, [19, 20], [[20, 21, 44], [19, 21, 23]]⟩,
  ⟨[(7, 9)], 2, [14, 17], [[14, 16, 18], [17, 18, 20]]⟩,
  ⟨[(1, 5), (2, 8), (4, 8), (5, 9), (6, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 273, 8785, 8589934596, 8, 38423121, 68177, 2247249],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [13], [], [12, 13], [], [], [6], [], [5, 6], [], [], [7], [], [], [0], [], [0, 1], [], [], [3], [], [], [3, 4], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [12, 13, 14], [5, 6, 9, 12, 13, 14, 15], [], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20], [5, 6, 9], [5, 6, 9, 12, 13, 14, 15, 16], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19], [5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16], [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22], [3, 4, 18], [0, 1, 2]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5152


open D5152
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5152
namespace Bench.D5160
namespace D5160
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 15), (1, 19), (2, 3), (2, 14), (2, 15), (3, 4), (3, 14), (3, 18), (4, 5), (4, 18), (5, 6), (5, 13), (5, 18), (6, 7), (6, 12), (6, 13), (7, 8), (7, 12), (8, 9), (8, 12), (8, 17), (9, 10), (9, 17), (10, 11), (10, 17), (10, 20), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 18), (14, 15), (14, 18), (15, 16), (15, 19), (16, 17), (16, 19), (16, 20), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 36, 43], [[35, 36, 43]]⟩,
  ⟨[], 1, [45, 46], [[43, 45, 46]]⟩,
  ⟨[(2, 3)], 1, [44, 47], [[44, 45, 47]]⟩,
  ⟨[(0, 4)], 2, [34, 42], [[34, 35, 41], [41, 42, 44]]⟩,
  ⟨[(0, 4)], 1, [30, 31], [[30, 31, 47]]⟩,
  ⟨[(2, 4)], 2, [27, 28], [[27, 29, 31], [28, 29, 46]]⟩,
  ⟨[(0, 5)], 1, [4, 5], [[4, 5, 42]]⟩,
  ⟨[(5, 6)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(3, 6)], 2, [7, 33], [[7, 8, 39], [33, 34, 39]]⟩,
  ⟨[(6, 7)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[], 1, [11, 40], [[10, 11, 40]]⟩,
  ⟨[(6, 8)], 2, [32, 38], [[37, 38, 40], [32, 33, 37]]⟩,
  ⟨[(2, 9)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(5, 8)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(5, 8)], 1, [18, 19], [[18, 19, 32]]⟩,
  ⟨[(2, 8)], 2, [14, 16], [[14, 15, 19], [15, 16, 38]]⟩,
  ⟨[(6, 8)], 2, [9, 12], [[9, 11, 13], [12, 13, 16]]⟩,
  ⟨[(0, 9)], 1, [25, 26], [[25, 26, 28]]⟩,
  ⟨[(1, 9)], 2, [22, 23], [[22, 24, 26], [23, 24, 36]]⟩,
  ⟨[(2, 9)], 2, [17, 20], [[17, 18, 21], [20, 21, 23]]⟩,
  ⟨[(0, 5), (1, 3), (2, 7), (3, 8), (4, 5), (5, 6), (6, 9), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[283209, 37449, 137, 17, 34360021577, 17977929, 2121, 4, 575820361],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [10], [], [], [18], [], [15], [], [], [5], [], [], [5, 6], [], [], [7], [], [0], [], [0, 1], [], [], [2], [], [2, 4], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [20], [7, 9], [5, 6, 7, 8, 9, 12, 13, 14, 15], [5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18], [], [0, 1, 3], [5, 6, 8, 12, 14, 15], [5, 6, 8], [16, 18], [14, 15], [5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 23], [10, 19], [0, 1, 3, 27], [5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24], [0, 1, 2, 3, 4, 21, 26, 27], [2, 4, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5160


open D5160
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5160
namespace Bench.D5464
namespace D5464
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 18), (2, 19), (3, 4), (3, 12), (3, 13), (3, 18), (4, 5), (4, 13), (5, 6), (5, 13), (5, 14), (6, 7), (6, 14), (6, 15), (7, 8), (7, 15), (8, 9), (8, 12), (8, 15), (8, 16), (9, 10), (9, 16), (10, 11), (10, 16), (10, 17), (11, 17), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (16, 17), (17, 18), (17, 19), (17, 20), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 33], [[1, 2, 33]]⟩,
  ⟨[], 1, [32, 45], [[32, 33, 45]]⟩,
  ⟨[], 1, [44, 47], [[44, 45, 47]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 47], [0, 2, 5]]⟩,
  ⟨[], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(0, 3)], 2, [7, 43], [[7, 8, 46], [43, 44, 46]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 43]]⟩,
  ⟨[(4, 5)], 1, [37, 42], [[37, 38, 42]]⟩,
  ⟨[(1, 5)], 2, [29, 30], [[30, 31, 42], [29, 31, 32]]⟩,
  ⟨[(3, 5), (4, 6)], 2, [6, 10], [[10, 12, 39], [6, 7, 12]]⟩,
  ⟨[(1, 6)], 1, [24, 26], [[24, 26, 37]]⟩,
  ⟨[(6, 7)], 1, [25, 36], [[24, 25, 36]]⟩,
  ⟨[(1, 8)], 1, [11, 34], [[10, 11, 34]]⟩,
  ⟨[(1, 8)], 2, [40, 41], [[34, 35, 40], [35, 36, 41]]⟩,
  ⟨[(4, 8), (6, 9)], 2, [23, 27], [[27, 28, 30], [23, 26, 28]]⟩,
  ⟨[(6, 9)], 1, [19, 20], [[19, 20, 41]]⟩,
  ⟨[(4, 10)], 2, [15, 16], [[16, 17, 40], [15, 17, 19]]⟩,
  ⟨[(1, 9)], 2, [9, 13], [[13, 14, 16], [9, 11, 14]]⟩,
  ⟨[(4, 9), (7, 10)], 2, [18, 21], [[21, 22, 25], [18, 20, 22]]⟩,
  ⟨[(0, 2), (1, 2), (2, 5), (3, 4), (4, 7), (6, 9), (7, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1097, 2121, 139849, 1090121, 69509705, 2292490825, 137, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [24], [], [], [22], [], [], [], [15], [], [3], [], [2, 3], [], [], [5], [], [], [1], [], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12], [0, 1], [], [], [8], [], [7, 8], [], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [11], [2, 3, 4, 9, 11], [2, 3, 4, 5, 6, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18], [14, 15], [2, 3, 4], [5, 6], [7, 8, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25], [20, 22], [23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5464


open D5464
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5464
namespace Bench.D5465
namespace D5465
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 13), (0, 18), (1, 2), (1, 13), (2, 3), (2, 13), (2, 14), (3, 4), (3, 14), (3, 15), (4, 5), (4, 15), (5, 6), (5, 12), (5, 15), (5, 16), (6, 7), (6, 16), (7, 8), (7, 16), (7, 17), (7, 19), (8, 9), (8, 19), (8, 20), (9, 10), (9, 20), (10, 11), (10, 18), (10, 20), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (16, 17), (17, 18), (17, 19), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 39, 43], [[38, 39, 43]]⟩,
  ⟨[(0, 2)], 1, [37, 42], [[37, 38, 42]]⟩,
  ⟨[(0, 3)], 1, [44, 45], [[43, 44, 45]]⟩,
  ⟨[(0, 4)], 2, [22, 24], [[22, 23, 42], [23, 24, 44]]⟩,
  ⟨[], 1, [21, 26], [[21, 24, 26]]⟩,
  ⟨[(0, 4)], 2, [27, 46], [[26, 27, 47], [45, 46, 47]]⟩,
  ⟨[(4, 5)], 1, [25, 29], [[25, 27, 29]]⟩,
  ⟨[(4, 5)], 2, [28, 31], [[31, 32, 46], [28, 29, 32]]⟩,
  ⟨[(2, 6)], 1, [16, 18], [[16, 18, 37]]⟩,
  ⟨[(3, 6)], 2, [15, 19], [[15, 18, 20], [19, 20, 22]]⟩,
  ⟨[(1, 7)], 1, [2, 4], [[2, 4, 39]]⟩,
  ⟨[], 1, [33], [[1, 4, 33]]⟩,
  ⟨[(2, 7)], 2, [30], [[30, 31, 33]]⟩,
  ⟨[(2, 7)], 1, [3, 34], [[2, 3, 34]]⟩,
  ⟨[], 1, [35, 40], [[34, 35, 40]]⟩,
  ⟨[(3, 9)], 2, [17, 41], [[16, 17, 36], [35, 36, 41]]⟩,
  ⟨[(3, 9)], 1, [8, 9], [[8, 9, 40]]⟩,
  ⟨[(7, 10)], 2, [0, 5], [[5, 6, 8], [0, 3, 6]]⟩,
  ⟨[(3, 9), (7, 10)], 2, [7, 12], [[11, 12, 41], [7, 9, 11]]⟩,
  ⟨[(8, 9)], 2, [10, 13], [[10, 12, 14], [13, 14, 17]]⟩,
  ⟨[(0, 3), (1, 7), (2, 8), (3, 9), (4, 10), (5, 6), (6, 7), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 545, 4257, 271521, 8955041, 16, 17343649, 136881313],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [5], [], [4, 5], [], [], [3], [], [], [0], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1], [], [], [14], [], [14, 15], [], [], [], [22], [], [], [19], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [10], [4, 5, 6, 9, 10], [2, 3, 4, 5, 6, 8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 23, 26], [13], [4, 5, 6], [2, 3], [14, 15, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 23, 26, 27], [24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27], [20, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5465


open D5465
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5465
noncomputable def D5100seed1_0 := weave 18 Bench.D5100.init Bench.D5103.init
noncomputable def D5100seed1_1 := weave 18 Bench.D5106.init Bench.D5111.init
noncomputable def D5100seed1_2 := weave 18 Bench.D5152.init Bench.D5160.init
noncomputable def D5100seed1_3 := weave 18 Bench.D5464.init Bench.D5465.init
noncomputable def D5100seed2_0 := weave 19 D5100seed1_0 D5100seed1_1
noncomputable def D5100seed2_1 := weave 19 D5100seed1_2 D5100seed1_3
noncomputable def D5100seed3_0 := weave 20 D5100seed2_0 D5100seed2_1
theorem D5100v0 : Verified Wide12x3.dims Wide12x3.wires D5100seed3_0 0 D5100seed3_0 := start _ _ _
theorem D5100ck9 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 9 D5100seed3_0 = true := by decide +kernel
theorem D5100v9 : Verified Wide12x3.dims Wide12x3.wires D5100seed3_0 9 (validMask Wide12x3.dims) := chunk_verified (n:=9) Wide12x3.good Wide12x3.perm D5100v0 D5100ck9
theorem D5100split3_0 : Full Wide12x2.dims Wide12x2.wires D5100seed2_0 9 ∧ Full Wide12x2.dims Wide12x2.wires D5100seed2_1 9 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D5100v9
theorem D5100split2_0 : Full Wide12x1.dims Wide12x1.wires D5100seed1_0 9 ∧ Full Wide12x1.dims Wide12x1.wires D5100seed1_1 9 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D5100split3_0.1
theorem D5100split2_1 : Full Wide12x1.dims Wide12x1.wires D5100seed1_2 9 ∧ Full Wide12x1.dims Wide12x1.wires D5100seed1_3 9 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D5100split3_0.2
theorem D5100split1_0 : Full gs net Bench.D5100.init 9 ∧ Full gs net Bench.D5103.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5100split2_0.1
theorem D5100split1_1 : Full gs net Bench.D5106.init 9 ∧ Full gs net Bench.D5111.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5100split2_0.2
theorem D5100split1_2 : Full gs net Bench.D5152.init 9 ∧ Full gs net Bench.D5160.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5100split2_1.1
theorem D5100split1_3 : Full gs net Bench.D5464.init 9 ∧ Full gs net Bench.D5465.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5100split2_1.2
theorem Bench.D5100.result : Certified Bench.D5100.D5100.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5100.program_ok routing D5100split1_0.1
#print axioms Bench.D5100.result
theorem Bench.D5103.result : Certified Bench.D5103.D5103.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5103.program_ok routing D5100split1_0.2
#print axioms Bench.D5103.result
theorem Bench.D5106.result : Certified Bench.D5106.D5106.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5106.program_ok routing D5100split1_1.1
#print axioms Bench.D5106.result
theorem Bench.D5111.result : Certified Bench.D5111.D5111.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5111.program_ok routing D5100split1_1.2
#print axioms Bench.D5111.result
theorem Bench.D5152.result : Certified Bench.D5152.D5152.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5152.program_ok routing D5100split1_2.1
#print axioms Bench.D5152.result
theorem Bench.D5160.result : Certified Bench.D5160.D5160.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5160.program_ok routing D5100split1_2.2
#print axioms Bench.D5160.result
theorem Bench.D5464.result : Certified Bench.D5464.D5464.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5464.program_ok routing D5100split1_3.1
#print axioms Bench.D5464.result
theorem Bench.D5465.result : Certified Bench.D5465.D5465.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5465.program_ok routing D5100split1_3.2
#print axioms Bench.D5465.result
