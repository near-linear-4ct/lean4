import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D5480
namespace D5480
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 13), (1, 2), (1, 12), (2, 3), (2, 12), (2, 19), (3, 4), (3, 19), (4, 5), (4, 18), (4, 19), (5, 6), (5, 17), (5, 18), (6, 7), (6, 14), (6, 15), (6, 16), (6, 17), (7, 8), (7, 16), (8, 9), (8, 16), (8, 20), (9, 10), (9, 20), (10, 11), (10, 13), (10, 20), (11, 13), (12, 13), (12, 14), (12, 17), (12, 18), (12, 19), (13, 14), (13, 15), (13, 20), (14, 15), (14, 17), (15, 16), (15, 20), (16, 20), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 35, 42], [[34, 35, 42]]⟩,
  ⟨[], 1, [18, 21], [[18, 21, 42]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 21]]⟩,
  ⟨[(1, 3)], 2, [16, 36], [[15, 16, 46], [35, 36, 46]]⟩,
  ⟨[(2, 4)], 1, [19, 41], [[18, 19, 41]]⟩,
  ⟨[(0, 4)], 2, [33, 39], [[38, 39, 41], [33, 34, 38]]⟩,
  ⟨[(2, 5)], 1, [37, 47], [[36, 37, 47]]⟩,
  ⟨[(3, 5)], 2, [11, 13], [[11, 12, 16], [12, 13, 47]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 13]]⟩,
  ⟨[(3, 6)], 2, [6, 7], [[6, 8, 10], [7, 8, 37]]⟩,
  ⟨[(0, 7)], 1, [20, 43], [[19, 20, 43]]⟩,
  ⟨[(2, 7)], 2, [40, 45], [[43, 44, 45], [39, 40, 44]]⟩,
  ⟨[(0, 8)], 1, [4, 5], [[4, 5, 7]]⟩,
  ⟨[(4, 8)], 2, [0, 3], [[0, 2, 5], [2, 3, 33]]⟩,
  ⟨[], 1, [32], [[1, 3, 32]]⟩,
  ⟨[(7, 8)], 2, [29, 31], [[29, 30, 32], [30, 31, 40]]⟩,
  ⟨[(0, 9)], 1, [25, 26], [[25, 26, 45]]⟩,
  ⟨[(2, 10)], 2, [17, 22], [[22, 23, 25], [17, 20, 23]]⟩,
  ⟨[(0, 9), (2, 10)], 2, [24, 27], [[24, 26, 28], [27, 28, 31]]⟩,
  ⟨[(0, 7), (1, 4), (2, 6), (4, 5), (6, 7), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 281169, 543313, 1067601, 35409, 4689, 273, 71453265],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [8], [], [8, 10], [], [], [14], [], [], [14, 16], [], [], [17], [], [], [], [], [25], [], [3], [], [2, 3], [], [], [0], [], [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [9], [8, 10, 14, 15, 16, 17, 18, 19, 23, 24, 25, 26, 27], [8, 10, 14, 15, 16, 17, 18, 19, 23, 24], [8, 10, 14, 15, 16, 18, 19], [8, 10, 15], [8, 9, 10, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27], [8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [22], [25, 26], [13], [2, 3, 4, 11, 13], [2, 3, 4], [17, 23], [14, 16, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5480


open D5480
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5480
namespace Bench.D5482
namespace D5482
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 12), (2, 16), (3, 4), (3, 12), (4, 5), (4, 12), (4, 17), (5, 6), (5, 17), (6, 7), (6, 17), (6, 20), (7, 8), (7, 20), (8, 9), (8, 19), (8, 20), (9, 10), (9, 13), (9, 14), (9, 19), (10, 11), (10, 14), (10, 15), (11, 15), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 17), (13, 19), (14, 15), (15, 16), (15, 18), (16, 18), (17, 19), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 44], [[4, 5, 44]]⟩,
  ⟨[(0, 2)], 2, [31, 42], [[42, 43, 44], [31, 32, 43]]⟩,
  ⟨[(0, 3)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(0, 3)], 2, [7, 35], [[7, 8, 36], [35, 36, 42]]⟩,
  ⟨[(2, 4)], 1, [28, 30], [[28, 30, 31]]⟩,
  ⟨[(2, 4)], 2, [29, 34], [[34, 35, 41], [29, 30, 41]]⟩,
  ⟨[(4, 5)], 1, [24, 26], [[24, 26, 29]]⟩,
  ⟨[(4, 5)], 2, [25, 33], [[25, 26, 38], [33, 34, 38]]⟩,
  ⟨[], 1, [37, 39], [[33, 37, 39]]⟩,
  ⟨[(5, 6)], 2, [27, 45], [[25, 27, 40], [39, 40, 45]]⟩,
  ⟨[(3, 7)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(5, 7)], 2, [9, 13], [[9, 10, 12], [12, 13, 37]]⟩,
  ⟨[(6, 8)], 1, [21, 22], [[21, 22, 27]]⟩,
  ⟨[(3, 8)], 2, [23, 46], [[22, 23, 47], [45, 46, 47]]⟩,
  ⟨[(6, 9)], 1, [11, 15], [[11, 13, 15]]⟩,
  ⟨[(6, 9)], 2, [14, 18], [[17, 18, 46], [14, 15, 17]]⟩,
  ⟨[(8, 9)], 2, [16, 19], [[16, 18, 20], [19, 20, 23]]⟩,
  ⟨[(0, 1), (2, 5), (3, 7), (4, 6), (5, 8), (6, 9), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 36260425, 69814857, 1093225033, 17, 8777, 4, 4803145, 281161],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [26], [], [], [22], [], [10], [], [8, 10], [], [], [4], [], [3, 4], [], [], [0], [], [], [0, 1], [], [], [], [7], [], [16], [], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [20, 22], [8, 9, 10], [14], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12], [7, 11], [16, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26], [25, 26], [0, 1, 2, 3, 4, 5, 6], [2, 3, 4], [0, 1, 5]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5482


open D5482
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5482
namespace Bench.D5483
namespace D5483
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 16), (0, 17), (1, 2), (1, 17), (2, 3), (2, 13), (2, 17), (3, 4), (3, 13), (4, 5), (4, 13), (4, 15), (5, 6), (5, 15), (6, 7), (6, 14), (6, 15), (6, 18), (6, 20), (7, 8), (7, 20), (8, 9), (8, 19), (8, 20), (9, 10), (9, 19), (10, 11), (10, 12), (10, 19), (11, 12), (11, 16), (12, 13), (12, 14), (12, 16), (12, 18), (12, 19), (13, 14), (13, 15), (13, 16), (13, 17), (14, 15), (14, 18), (16, 17), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[], 1, [31, 35], [[31, 32, 35]]⟩,
  ⟨[], 1, [33, 40], [[33, 35, 40]]⟩,
  ⟨[(0, 2)], 2, [3, 41], [[40, 41, 44], [2, 3, 44]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 41]]⟩,
  ⟨[(3, 4)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[], 1, [9, 12], [[9, 10, 12]]⟩,
  ⟨[], 1, [13, 39], [[12, 13, 39]]⟩,
  ⟨[(0, 6)], 2, [34, 42], [[38, 39, 42], [33, 34, 38]]⟩,
  ⟨[(2, 6), (3, 7)], 2, [0, 4], [[4, 5, 8], [0, 3, 5]]⟩,
  ⟨[(3, 7)], 1, [17, 18], [[17, 18, 42]]⟩,
  ⟨[(0, 7)], 2, [11, 14], [[14, 15, 18], [11, 13, 15]]⟩,
  ⟨[(0, 7), (2, 8)], 2, [19, 36], [[17, 19, 43], [34, 36, 43]]⟩,
  ⟨[], 1, [37, 45], [[36, 37, 45]]⟩,
  ⟨[(7, 8)], 2, [20, 47], [[45, 46, 47], [19, 20, 46]]⟩,
  ⟨[(1, 8), (7, 9)], 2, [28, 30], [[29, 30, 37], [28, 29, 31]]⟩,
  ⟨[(7, 9)], 1, [24, 25], [[24, 25, 47]]⟩,
  ⟨[(7, 10)], 2, [23, 26], [[23, 24, 27], [26, 27, 30]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [16, 21], [[21, 22, 25], [16, 20, 22]]⟩,
  ⟨[(0, 6), (1, 3), (2, 4), (3, 5), (4, 6), (5, 6), (6, 9), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[614550097, 145, 150097, 8785, 4, 8, 543313, 18958929, 1067601],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [16], [], [], [15, 16], [], [21], [], [20, 21], [], [], [13], [], [], [12, 13], [], [], [], [1], [], [], [0, 1], [], [2], [], [], [2, 3], [6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 7, 8, 9], [2, 3, 5], [12, 13, 14, 17, 19, 20, 21], [19, 20, 21], [15, 16, 22, 23, 24], [15, 16, 22], [12, 13, 14], [10], [24], [0, 1, 4, 7, 8], [8], [0, 1, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5483


open D5483
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5483
namespace Bench.D5484
namespace D5484
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 16), (0, 17), (0, 18), (1, 2), (1, 18), (1, 20), (2, 3), (2, 20), (3, 4), (3, 19), (3, 20), (4, 5), (4, 13), (4, 19), (5, 6), (5, 13), (5, 15), (6, 7), (6, 15), (7, 8), (7, 14), (7, 15), (8, 9), (8, 12), (8, 14), (9, 10), (9, 12), (10, 11), (10, 12), (10, 17), (11, 17), (12, 13), (12, 14), (12, 16), (12, 17), (13, 14), (13, 15), (13, 16), (13, 18), (13, 19), (14, 15), (16, 17), (16, 18), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [10, 11, 15], [[10, 11, 15]]⟩,
  ⟨[(1, 2)], 1, [12, 47], [[11, 12, 47]]⟩,
  ⟨[], 1, [45, 46], [[45, 46, 47]]⟩,
  ⟨[(1, 4)], 2, [14, 40], [[14, 15, 41], [40, 41, 45]]⟩,
  ⟨[], 1, [39, 44], [[39, 40, 44]]⟩,
  ⟨[], 1, [2, 4], [[2, 4, 44]]⟩,
  ⟨[(1, 5)], 2, [0, 7], [[6, 7, 46], [0, 4, 6]]⟩,
  ⟨[(4, 6)], 1, [33, 35], [[33, 35, 39]]⟩,
  ⟨[(1, 6)], 2, [3, 36], [[35, 36, 43], [2, 3, 43]]⟩,
  ⟨[(2, 6), (4, 7)], 2, [5, 8], [[8, 9, 12], [5, 7, 9]]⟩,
  ⟨[(2, 7)], 1, [32], [[1, 3, 32]]⟩,
  ⟨[(4, 6)], 2, [29, 30], [[29, 31, 32], [30, 31, 36]]⟩,
  ⟨[(1, 7)], 1, [34, 37], [[33, 34, 37]]⟩,
  ⟨[(7, 8)], 1, [25, 26], [[25, 26, 34]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 26]]⟩,
  ⟨[(7, 9)], 2, [23, 38], [[22, 23, 42], [37, 38, 42]]⟩,
  ⟨[(3, 9)], 2, [13, 18], [[13, 14, 17], [17, 18, 38]]⟩,
  ⟨[(1, 9), (8, 10)], 2, [24, 27], [[27, 28, 30], [24, 25, 28]]⟩,
  ⟨[(3, 9), (8, 10)], 2, [16, 19], [[19, 20, 23], [16, 18, 20]]⟩,
  ⟨[(0, 5), (1, 4), (3, 5), (5, 9), (6, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[36250913, 17697, 4793633, 271649, 4, 8, 16, 2337, 129],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [20], [], [], [15], [], [], [14, 15], [], [], [27], [], [4], [], [], [1], [], [], [0, 1], [], [], [8], [], [3], [], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 4, 5, 6, 7, 8, 9, 10], [8, 9], [0, 1, 4, 5, 6, 7, 8, 9, 10, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 4, 5, 6, 7], [4, 5], [14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27], [14, 15, 19, 20, 23, 24, 25, 26, 27], [23, 27], [0, 1, 6], [17], [21], [14, 15, 19, 20, 25, 26], [19, 20], [14, 15, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5484


open D5484
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5484
namespace Bench.D5485
namespace D5485
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (0, 19), (1, 2), (1, 13), (2, 3), (2, 13), (2, 14), (3, 4), (3, 14), (4, 5), (4, 14), (4, 15), (5, 6), (5, 15), (5, 16), (5, 17), (5, 20), (6, 7), (6, 20), (7, 8), (7, 18), (7, 20), (8, 9), (8, 18), (9, 10), (9, 12), (9, 18), (10, 11), (10, 12), (10, 19), (11, 19), (12, 13), (12, 16), (12, 17), (12, 18), (12, 19), (13, 14), (13, 15), (13, 16), (13, 19), (14, 15), (15, 16), (16, 17), (17, 18), (17, 20), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [15, 16, 43], [[15, 16, 43]]⟩,
  ⟨[(0, 2)], 1, [11, 13], [[11, 13, 15]]⟩,
  ⟨[], 1, [12, 42], [[12, 13, 42]]⟩,
  ⟨[(0, 3)], 2, [38, 40], [[38, 39, 42], [39, 40, 43]]⟩,
  ⟨[(1, 4)], 1, [17, 44], [[16, 17, 44]]⟩,
  ⟨[(4, 5)], 1, [18, 46], [[17, 18, 46]]⟩,
  ⟨[], 1, [45, 47], [[45, 46, 47]]⟩,
  ⟨[(4, 7)], 2, [34, 36], [[35, 36, 45], [34, 35, 44]]⟩,
  ⟨[(1, 7)], 2, [33], [[33, 34, 40]]⟩,
  ⟨[], 1, [37, 41], [[33, 37, 41]]⟩,
  ⟨[], 1, [2, 3], [[2, 3, 41]]⟩,
  ⟨[], 1, [32], [[1, 3, 32]]⟩,
  ⟨[(6, 7)], 2, [29, 30], [[30, 31, 37], [29, 31, 32]]⟩,
  ⟨[(4, 8)], 1, [22, 23], [[22, 23, 47]]⟩,
  ⟨[(5, 8)], 2, [14, 19], [[14, 18, 20], [19, 20, 23]]⟩,
  ⟨[(1, 8), (4, 9)], 2, [26, 28], [[27, 28, 36], [26, 27, 30]]⟩,
  ⟨[(5, 8)], 2, [21, 24], [[24, 25, 28], [21, 22, 25]]⟩,
  ⟨[(3, 9)], 1, [7, 8], [[7, 8, 38]]⟩,
  ⟨[(6, 10)], 2, [0, 4], [[0, 2, 5], [4, 5, 7]]⟩,
  ⟨[(0, 9), (6, 10)], 2, [6, 9], [[6, 8, 10], [9, 10, 12]]⟩,
  ⟨[(1, 6), (2, 9), (3, 10), (4, 9), (5, 6), (6, 9), (7, 8), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[153635409, 4, 273, 8785, 68177, 133713, 4737617, 8, 264785],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [2], [], [2, 3], [], [], [0], [], [0, 1], [], [], [26], [], [], [], [], [9], [], [], [9, 10], [], [6], [], [], [5, 6], [], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6, 7, 9, 10, 11, 18, 19, 20, 21, 22], [5, 6, 7, 9, 10, 11, 18, 20, 21], [5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4], [0, 1, 2, 3, 4, 23, 25], [0, 1, 2, 3, 4, 23, 24, 25, 26, 27], [15], [0, 1, 25], [26, 27], [22], [9, 10, 11, 20, 21], [21], [9, 10, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5485


open D5485
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5485
namespace Bench.D5487
namespace D5487
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (0, 15), (1, 2), (1, 15), (1, 16), (2, 3), (2, 16), (3, 4), (3, 12), (3, 16), (3, 20), (4, 5), (4, 20), (5, 6), (5, 19), (5, 20), (6, 7), (6, 19), (7, 8), (7, 18), (7, 19), (8, 9), (8, 14), (8, 17), (8, 18), (9, 10), (9, 17), (10, 11), (10, 13), (10, 17), (11, 13), (12, 13), (12, 14), (12, 15), (12, 16), (12, 18), (12, 19), (12, 20), (13, 14), (13, 15), (13, 17), (14, 17), (14, 18), (15, 16), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 37, 44], [[34, 37, 44]]⟩,
  ⟨[(1, 2)], 1, [38, 46], [[37, 38, 46]]⟩,
  ⟨[(0, 3)], 1, [33, 40], [[33, 34, 40]]⟩,
  ⟨[(2, 4)], 1, [39, 47], [[38, 39, 47]]⟩,
  ⟨[(3, 5)], 1, [35, 41], [[33, 35, 41]]⟩,
  ⟨[(5, 6)], 1, [36, 45], [[35, 36, 45]]⟩,
  ⟨[(4, 7)], 2, [11, 12], [[10, 12, 39], [10, 11, 36]]⟩,
  ⟨[(0, 7)], 1, [21, 22], [[21, 22, 46]]⟩,
  ⟨[(1, 8)], 2, [20, 24], [[20, 21, 26], [24, 26, 44]]⟩,
  ⟨[(2, 7)], 2, [25, 42], [[24, 25, 43], [40, 42, 43]]⟩,
  ⟨[(7, 8)], 1, [23, 28], [[23, 25, 28]]⟩,
  ⟨[(7, 8)], 2, [27, 30], [[27, 28, 31], [30, 31, 42]]⟩,
  ⟨[(5, 9)], 1, [2, 3], [[2, 3, 41]]⟩,
  ⟨[(9, 10)], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(5, 9)], 2, [29], [[29, 30, 32]]⟩,
  ⟨[(4, 8), (5, 9)], 2, [0, 6], [[0, 3, 5], [5, 6, 45]]⟩,
  ⟨[(1, 9)], 1, [18, 19], [[18, 19, 22]]⟩,
  ⟨[(3, 9)], 2, [15, 17], [[16, 17, 47], [15, 16, 19]]⟩,
  ⟨[(0, 9)], 2, [9, 13], [[13, 14, 17], [9, 12, 14]]⟩,
  ⟨[(1, 9), (6, 10)], 2, [4, 7], [[7, 8, 11], [4, 6, 8]]⟩,
  ⟨[(0, 8), (1, 9), (2, 10), (3, 9), (4, 6), (5, 8), (6, 9), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1169, 4, 18129553, 8, 65, 34906769, 2400913, 74385, 4241],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [7], [], [], [1], [], [], [0, 1], [], [], [3], [], [], [2, 3], [], [5], [], [], [5, 6], [], [], [], [17], [], [14], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 7, 8, 11, 21, 22, 23], [2, 3, 4, 5, 6, 17, 18, 19, 20, 24, 26, 27], [0, 1, 7, 8, 21, 22], [0, 1, 21], [2, 3, 4, 5, 6, 19, 20, 24, 26], [2, 3, 4, 20, 24], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [15], [17, 18], [7, 8], [5, 6, 19], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5487


open D5487
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5487
namespace Bench.D5488
namespace D5488
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (0, 14), (0, 19), (1, 2), (1, 19), (2, 3), (2, 19), (2, 20), (3, 4), (3, 20), (4, 5), (4, 18), (4, 20), (5, 6), (5, 17), (5, 18), (6, 7), (6, 15), (6, 16), (6, 17), (7, 8), (7, 16), (8, 9), (8, 13), (8, 16), (9, 10), (9, 13), (10, 11), (10, 13), (10, 14), (11, 14), (12, 13), (12, 14), (12, 15), (12, 17), (12, 18), (12, 19), (12, 20), (13, 14), (13, 15), (13, 16), (15, 16), (15, 17), (17, 18), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 32], [[1, 3, 32]]⟩,
  ⟨[(0, 1)], 1, [2, 34], [[2, 3, 34]]⟩,
  ⟨[], 1, [33, 40], [[33, 34, 40]]⟩,
  ⟨[(0, 2)], 2, [29, 30], [[30, 31, 40], [29, 31, 32]]⟩,
  ⟨[(0, 3)], 1, [35, 41], [[33, 35, 41]]⟩,
  ⟨[], 1, [42, 43], [[41, 42, 43]]⟩,
  ⟨[], 1, [19, 20], [[19, 20, 43]]⟩,
  ⟨[(3, 6)], 2, [21, 36], [[19, 21, 44], [35, 36, 44]]⟩,
  ⟨[(5, 6)], 1, [15, 16], [[15, 16, 21]]⟩,
  ⟨[(5, 6)], 2, [17, 37], [[16, 17, 45], [36, 37, 45]]⟩,
  ⟨[], 1, [39, 46], [[37, 39, 46]]⟩,
  ⟨[(6, 7)], 2, [12, 14], [[13, 14, 46], [12, 13, 17]]⟩,
  ⟨[(1, 7), (6, 8)], 2, [4, 47], [[2, 4, 38], [38, 39, 47]]⟩,
  ⟨[], 1, [8, 9], [[8, 9, 47]]⟩,
  ⟨[(6, 8)], 2, [7, 10], [[7, 9, 11], [10, 11, 14]]⟩,
  ⟨[(6, 8), (7, 9)], 2, [0, 5], [[5, 6, 8], [0, 4, 6]]⟩,
  ⟨[(4, 9)], 1, [25, 26], [[25, 26, 42]]⟩,
  ⟨[(0, 10)], 2, [24, 27], [[24, 25, 28], [27, 28, 30]]⟩,
  ⟨[(0, 9), (3, 10)], 2, [18, 22], [[18, 20, 23], [22, 23, 26]]⟩,
  ⟨[(0, 8), (1, 4), (2, 6), (3, 7), (6, 9), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 38048929, 8, 562337, 1086625, 70817, 9377, 16, 545],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [6], [], [5, 6], [], [], [7], [], [], [7, 8], [], [], [13], [], [], [], [17], [], [0], [], [], [0, 1], [], [2], [], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [26], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [5, 6, 7, 8, 9, 10, 11, 12, 14], [10], [5, 6, 9, 10, 11], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26], [0, 1, 4, 20, 21], [0, 1, 4], [20], [17, 18], [13, 15], [7, 8, 12], [5, 6, 9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5488


open D5488
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5488
namespace Bench.D5489
namespace D5489
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 18), (0, 19), (1, 2), (1, 19), (1, 20), (2, 3), (2, 20), (3, 4), (3, 12), (3, 14), (3, 20), (4, 5), (4, 14), (5, 6), (5, 13), (5, 14), (6, 7), (6, 13), (7, 8), (7, 13), (7, 16), (8, 9), (8, 16), (9, 10), (9, 15), (9, 16), (9, 17), (10, 11), (10, 17), (10, 18), (11, 18), (12, 13), (12, 14), (12, 15), (12, 17), (12, 18), (12, 19), (12, 20), (13, 14), (13, 15), (13, 16), (15, 16), (15, 17), (17, 18), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [5, 6, 47], [[5, 6, 47]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 47]]⟩,
  ⟨[(2, 3)], 1, [37, 46], [[37, 38, 46]]⟩,
  ⟨[(0, 3)], 2, [0, 2], [[2, 3, 46], [0, 3, 5]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[], 1, [29, 31], [[29, 31, 32]]⟩,
  ⟨[(0, 4)], 2, [30, 36], [[30, 31, 45], [36, 37, 45]]⟩,
  ⟨[(2, 5)], 1, [10, 12], [[10, 12, 39]]⟩,
  ⟨[(1, 5)], 2, [4, 7], [[4, 6, 8], [7, 8, 12]]⟩,
  ⟨[(4, 6)], 1, [25, 28], [[25, 28, 30]]⟩,
  ⟨[(2, 6)], 2, [26, 35], [[26, 28, 44], [35, 36, 44]]⟩,
  ⟨[(6, 7)], 1, [27, 43], [[26, 27, 43]]⟩,
  ⟨[(6, 7)], 2, [33, 42], [[41, 42, 43], [33, 35, 41]]⟩,
  ⟨[(1, 8)], 2, [11, 40], [[33, 34, 40], [10, 11, 34]]⟩,
  ⟨[(7, 8)], 1, [9, 14], [[9, 11, 14]]⟩,
  ⟨[(7, 8)], 2, [13, 16], [[13, 14, 17], [16, 17, 40]]⟩,
  ⟨[], 1, [15, 19], [[15, 16, 19]]⟩,
  ⟨[(1, 9)], 2, [18, 22], [[18, 19, 21], [21, 22, 42]]⟩,
  ⟨[(6, 9)], 2, [20, 23], [[20, 22, 24], [23, 24, 27]]⟩,
  ⟨[(0, 3), (1, 5), (2, 4), (3, 7), (4, 8), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1169, 74385, 2193, 76849809, 4498065, 278176401, 4, 8, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [24], [], [], [16], [], [], [], [16, 17], [], [7], [], [], [5, 7], [], [4], [], [2, 4], [], [], [0], [], [], [0, 1], [], [], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27], [5, 6, 7, 8, 9], [9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [16, 17, 18, 23, 24, 25, 26, 27], [16, 17, 18, 24, 26, 27], [16, 17, 18], [5, 6, 7], [0, 1, 2, 3, 4, 10, 12], [2, 3, 4], [0, 1, 12], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 23, 24, 25, 26, 27], [23], [24, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5489


open D5489
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5489
noncomputable def D5480seed1_0 := weave 18 Bench.D5480.init Bench.D5482.init
noncomputable def D5480seed1_1 := weave 18 Bench.D5483.init Bench.D5484.init
noncomputable def D5480seed1_2 := weave 18 Bench.D5485.init Bench.D5487.init
noncomputable def D5480seed1_3 := weave 18 Bench.D5488.init Bench.D5489.init
noncomputable def D5480seed2_0 := weave 19 D5480seed1_0 D5480seed1_1
noncomputable def D5480seed2_1 := weave 19 D5480seed1_2 D5480seed1_3
noncomputable def D5480seed3_0 := weave 20 D5480seed2_0 D5480seed2_1
theorem D5480v0 : Verified Wide12x3.dims Wide12x3.wires D5480seed3_0 0 D5480seed3_0 := start _ _ _
theorem D5480ck8 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 8 D5480seed3_0 = true := by decide +kernel
theorem D5480v8 : Verified Wide12x3.dims Wide12x3.wires D5480seed3_0 8 (validMask Wide12x3.dims) := chunk_verified (n:=8) Wide12x3.good Wide12x3.perm D5480v0 D5480ck8
theorem D5480split3_0 : Full Wide12x2.dims Wide12x2.wires D5480seed2_0 8 ∧ Full Wide12x2.dims Wide12x2.wires D5480seed2_1 8 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D5480v8
theorem D5480split2_0 : Full Wide12x1.dims Wide12x1.wires D5480seed1_0 8 ∧ Full Wide12x1.dims Wide12x1.wires D5480seed1_1 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D5480split3_0.1
theorem D5480split2_1 : Full Wide12x1.dims Wide12x1.wires D5480seed1_2 8 ∧ Full Wide12x1.dims Wide12x1.wires D5480seed1_3 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D5480split3_0.2
theorem D5480split1_0 : Full gs net Bench.D5480.init 8 ∧ Full gs net Bench.D5482.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5480split2_0.1
theorem D5480split1_1 : Full gs net Bench.D5483.init 8 ∧ Full gs net Bench.D5484.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5480split2_0.2
theorem D5480split1_2 : Full gs net Bench.D5485.init 8 ∧ Full gs net Bench.D5487.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5480split2_1.1
theorem D5480split1_3 : Full gs net Bench.D5488.init 8 ∧ Full gs net Bench.D5489.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5480split2_1.2
theorem Bench.D5480.result : Certified Bench.D5480.D5480.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5480.program_ok routing D5480split1_0.1
#print axioms Bench.D5480.result
theorem Bench.D5482.result : Certified Bench.D5482.D5482.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5482.program_ok routing D5480split1_0.2
#print axioms Bench.D5482.result
theorem Bench.D5483.result : Certified Bench.D5483.D5483.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5483.program_ok routing D5480split1_1.1
#print axioms Bench.D5483.result
theorem Bench.D5484.result : Certified Bench.D5484.D5484.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5484.program_ok routing D5480split1_1.2
#print axioms Bench.D5484.result
theorem Bench.D5485.result : Certified Bench.D5485.D5485.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5485.program_ok routing D5480split1_2.1
#print axioms Bench.D5485.result
theorem Bench.D5487.result : Certified Bench.D5487.D5487.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5487.program_ok routing D5480split1_2.2
#print axioms Bench.D5487.result
theorem Bench.D5488.result : Certified Bench.D5488.D5488.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5488.program_ok routing D5480split1_3.1
#print axioms Bench.D5488.result
theorem Bench.D5489.result : Certified Bench.D5489.D5489.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5489.program_ok routing D5480split1_3.2
#print axioms Bench.D5489.result
