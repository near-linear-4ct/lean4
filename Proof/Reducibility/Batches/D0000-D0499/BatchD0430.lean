import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0430
namespace D0430
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 15), (1, 20), (2, 3), (2, 15), (3, 4), (3, 15), (3, 18), (4, 5), (4, 18), (5, 6), (5, 18), (5, 19), (6, 7), (6, 19), (7, 8), (7, 13), (7, 19), (8, 9), (8, 12), (8, 13), (8, 17), (9, 10), (9, 16), (9, 17), (10, 11), (10, 16), (11, 16), (11, 20), (12, 13), (12, 14), (12, 15), (12, 17), (12, 18), (13, 18), (13, 19), (14, 15), (14, 16), (14, 17), (14, 20), (15, 18), (15, 20), (16, 17), (16, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [25, 26, 29], [[25, 26, 29]]⟩,
  ⟨[], 1, [28, 30], [[28, 29, 30]]⟩,
  ⟨[], 1, [31, 46], [[30, 31, 46]]⟩,
  ⟨[], 1, [40, 42], [[40, 42, 46]]⟩,
  ⟨[(1, 5)], 2, [27, 41], [[26, 27, 45], [40, 41, 45]]⟩,
  ⟨[(1, 5)], 1, [39, 44], [[39, 42, 44]]⟩,
  ⟨[(1, 6)], 2, [34, 35], [[33, 34, 39], [33, 35, 41]]⟩,
  ⟨[(4, 5)], 2, [21, 22], [[22, 24, 35], [21, 24, 27]]⟩,
  ⟨[(3, 6)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(1, 5)], 2, [0, 4], [[4, 5, 44], [0, 2, 5]]⟩,
  ⟨[(4, 6)], 1, [36, 43], [[34, 36, 43]]⟩,
  ⟨[(3, 7)], 2, [23, 37], [[22, 23, 32], [32, 36, 37]]⟩,
  ⟨[(4, 7)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(3, 7)], 2, [6, 10], [[9, 10, 43], [6, 7, 9]]⟩,
  ⟨[(4, 8)], 1, [38, 47], [[37, 38, 47]]⟩,
  ⟨[(6, 9)], 2, [18, 20], [[19, 20, 38], [18, 19, 23]]⟩,
  ⟨[(6, 9)], 1, [14, 15], [[14, 15, 47]]⟩,
  ⟨[(6, 9)], 2, [13, 16], [[13, 15, 17], [16, 17, 20]]⟩,
  ⟨[(4, 9), (6, 10)], 2, [8, 11], [[8, 10, 12], [11, 12, 14]]⟩,
  ⟨[(0, 5), (1, 3), (2, 7), (3, 9), (4, 10), (5, 10), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4532553, 600393, 8594467145, 17, 69544265, 17115465, 1097, 35145, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [15], [], [10], [], [9, 10], [], [], [0], [], [0, 1], [], [], [2], [], [], [2, 3], [], [], [6], [], [], [], [18], [], [27], [26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [6, 11], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [17], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12], [0, 1, 2, 3, 4, 5, 7], [2, 3, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 19], [17, 18, 20, 22, 23], [17, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 21], [8, 9, 10], [14, 15], [18, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0430


open D0430
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0430
namespace Bench.D0444
namespace D0444
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 18), (3, 4), (3, 15), (3, 18), (4, 5), (4, 14), (4, 15), (5, 6), (5, 14), (6, 7), (6, 14), (6, 17), (7, 8), (7, 16), (7, 17), (8, 9), (8, 12), (8, 16), (9, 10), (9, 12), (10, 11), (10, 12), (10, 19), (11, 19), (11, 20), (12, 13), (12, 16), (12, 19), (13, 14), (13, 16), (13, 17), (13, 19), (14, 15), (14, 17), (14, 19), (15, 18), (15, 19), (15, 20), (16, 17), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [32, 33, 36], [[32, 33, 36]]⟩,
  ⟨[(1, 2)], 1, [23, 24], [[23, 24, 33]]⟩,
  ⟨[], 1, [19, 20], [[19, 20, 24]]⟩,
  ⟨[(1, 3)], 2, [21, 37], [[36, 37, 45], [20, 21, 45]]⟩,
  ⟨[(0, 4)], 1, [34, 38], [[32, 34, 38]]⟩,
  ⟨[(0, 4)], 2, [40, 41], [[35, 38, 41], [35, 37, 40]]⟩,
  ⟨[(3, 5)], 2, [16, 17], [[16, 18, 21], [17, 18, 40]]⟩,
  ⟨[(3, 5)], 1, [39, 43], [[39, 41, 43]]⟩,
  ⟨[], 1, [44, 47], [[43, 44, 47]]⟩,
  ⟨[(6, 7)], 1, [42, 46], [[42, 44, 46]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 46]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(6, 9)], 2, [30], [[30, 31, 47]]⟩,
  ⟨[(0, 8)], 2, [27, 28], [[28, 29, 34], [27, 29, 30]]⟩,
  ⟨[(2, 8)], 2, [22, 25], [[25, 26, 28], [22, 23, 26]]⟩,
  ⟨[(7, 9)], 1, [9, 10], [[9, 10, 42]]⟩,
  ⟨[(5, 10)], 2, [8, 12], [[12, 13, 39], [8, 9, 13]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [11, 14], [[14, 15, 17], [11, 12, 15]]⟩,
  ⟨[(0, 6), (1, 3), (2, 5), (3, 6), (4, 9), (5, 10), (6, 9), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[8997193, 4303964489, 4425, 585, 1132873, 280905, 17, 575228233, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [13], [], [2], [], [], [2, 3], [], [], [5], [], [1], [], [0, 1], [], [], [], [18], [], [], [25], [], [8], [], [7, 8], [], [10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [25, 26], [7, 8, 9], [0, 1, 18, 19, 21, 23, 24, 25, 26, 27], [25, 26, 27], [18, 23, 24, 25, 26, 27], [7, 8, 9, 22], [4, 5], [0, 1, 19], [0, 1, 7, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 6], [0, 1, 4, 5, 7, 8, 9, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 6, 13, 14, 15], [18, 24], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0444


open D0444
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0444
namespace Bench.D0445
namespace D0445
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 18), (3, 4), (3, 13), (3, 18), (4, 5), (4, 13), (4, 17), (5, 6), (5, 17), (6, 7), (6, 12), (6, 17), (7, 8), (7, 12), (8, 9), (8, 12), (8, 14), (9, 10), (9, 14), (9, 15), (10, 11), (10, 15), (10, 19), (11, 19), (11, 20), (12, 14), (12, 16), (12, 17), (13, 17), (13, 18), (13, 19), (13, 20), (14, 15), (14, 16), (15, 16), (15, 19), (16, 17), (16, 19), (17, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [32, 33, 40], [[32, 33, 40]]⟩,
  ⟨[], 1, [39, 41], [[39, 40, 41]]⟩,
  ⟨[(0, 3)], 1, [22, 23], [[22, 23, 32]]⟩,
  ⟨[(2, 3)], 2, [21, 26], [[25, 26, 39], [21, 23, 25]]⟩,
  ⟨[(0, 4)], 1, [42, 44], [[41, 42, 44]]⟩,
  ⟨[(1, 4)], 2, [34, 45], [[43, 44, 45], [33, 34, 43]]⟩,
  ⟨[(0, 4), (1, 5)], 2, [24, 29], [[28, 29, 42], [24, 26, 28]]⟩,
  ⟨[], 1, [27, 30], [[27, 29, 30]]⟩,
  ⟨[], 1, [31, 47], [[30, 31, 47]]⟩,
  ⟨[(6, 7)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(6, 7)], 1, [37, 38], [[37, 38, 47]]⟩,
  ⟨[], 1, [36, 46], [[36, 38, 46]]⟩,
  ⟨[(6, 8)], 2, [0, 4], [[0, 2, 5], [4, 5, 46]]⟩,
  ⟨[(1, 8), (7, 9)], 2, [35], [[35, 37, 45]]⟩,
  ⟨[(6, 8)], 1, [9, 10], [[9, 10, 36]]⟩,
  ⟨[(6, 9)], 2, [8, 13], [[8, 9, 12], [12, 13, 35]]⟩,
  ⟨[], 1, [11, 15], [[11, 13, 15]]⟩,
  ⟨[(0, 9)], 2, [14, 17], [[14, 15, 18], [17, 18, 34]]⟩,
  ⟨[(2, 9)], 2, [16, 19], [[19, 20, 22], [16, 17, 20]]⟩,
  ⟨[(6, 9), (7, 10)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(0, 1), (1, 9), (2, 10), (3, 8), (4, 9), (5, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[149833, 585, 8997193, 69814601, 8590084425, 8521, 17, 556353865, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [11], [], [0], [], [], [0, 1], [], [7], [], [], [6], [], [], [4, 6], [], [3], [], [2, 3], [], [], [24], [], [], [19], [], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 25], [], [4, 5, 6], [7, 8], [0, 1, 9], [2, 3, 4, 5, 6, 7, 8, 10, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 9, 11, 12, 13], [23, 24], [2, 3, 25, 27], [2, 3, 23, 24, 25, 26, 27], [18, 19], [4, 5, 6, 21], [2, 3, 18, 19, 22, 23, 24, 25, 26, 27], [2, 3, 4, 5, 6, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0445


open D0445
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0445
namespace Bench.D0807
namespace D0807
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 17), (1, 20), (2, 3), (2, 17), (3, 4), (3, 14), (3, 17), (4, 5), (4, 14), (4, 16), (5, 6), (5, 16), (6, 7), (6, 15), (6, 16), (7, 8), (7, 15), (8, 9), (8, 12), (8, 15), (9, 10), (9, 12), (10, 11), (10, 12), (10, 13), (10, 18), (10, 19), (11, 18), (11, 20), (12, 13), (12, 15), (13, 14), (13, 15), (13, 19), (14, 15), (14, 16), (14, 17), (14, 19), (15, 16), (17, 18), (17, 19), (17, 20), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [29, 30, 46], [[29, 30, 46]]⟩,
  ⟨[], 1, [43, 44], [[43, 44, 46]]⟩,
  ⟨[(2, 3)], 1, [45, 47], [[43, 45, 47]]⟩,
  ⟨[(0, 3)], 2, [26, 32], [[26, 29, 31], [31, 32, 47]]⟩,
  ⟨[], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(0, 3)], 2, [0, 4], [[4, 5, 45], [0, 2, 5]]⟩,
  ⟨[(2, 4)], 1, [40, 41], [[40, 41, 44]]⟩,
  ⟨[(4, 5)], 1, [9, 10], [[9, 10, 40]]⟩,
  ⟨[(2, 5)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(1, 5), (4, 6)], 2, [28, 35], [[28, 30, 37], [35, 37, 41]]⟩,
  ⟨[], 1, [36, 38], [[35, 36, 38]]⟩,
  ⟨[(5, 7)], 2, [27, 34], [[33, 34, 36], [27, 28, 33]]⟩,
  ⟨[(2, 7)], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(5, 7)], 2, [13, 42], [[12, 13, 39], [38, 39, 42]]⟩,
  ⟨[(7, 8)], 1, [11, 15], [[11, 13, 15]]⟩,
  ⟨[(7, 8)], 2, [14, 17], [[17, 18, 42], [14, 15, 18]]⟩,
  ⟨[(2, 9)], 1, [22, 23], [[22, 23, 34]]⟩,
  ⟨[(2, 9)], 2, [16, 19], [[16, 17, 20], [19, 20, 23]]⟩,
  ⟨[(2, 9), (6, 10)], 2, [21, 24], [[21, 22, 25], [24, 25, 27]]⟩,
  ⟨[(0, 3), (2, 4), (3, 5), (4, 7), (5, 8), (6, 7), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4802889, 287918409, 585, 149833, 8521, 17, 556353865, 1093224777, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [21], [], [16], [], [], [16, 17], [], [10], [], [], [7], [], [], [6, 7], [], [2], [], [], [2, 3], [], [0], [], [0, 1], [], [], [], [23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27], [0, 1, 12], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 11, 12], [14], [5, 6, 7, 8, 9, 10], [8, 10], [16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [20, 21], [27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0807


open D0807
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0807
namespace Bench.D0809
namespace D0809
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 13), (1, 17), (1, 20), (2, 3), (2, 12), (2, 13), (3, 4), (3, 12), (4, 5), (4, 12), (4, 16), (5, 6), (5, 15), (5, 16), (6, 7), (6, 15), (6, 19), (7, 8), (7, 14), (7, 19), (8, 9), (8, 14), (9, 10), (9, 14), (9, 18), (10, 11), (10, 18), (11, 18), (11, 20), (12, 13), (12, 16), (13, 15), (13, 16), (13, 17), (13, 19), (14, 18), (14, 19), (15, 16), (15, 19), (17, 18), (17, 19), (17, 20), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [15, 16, 19], [[15, 16, 19]]⟩,
  ⟨[(1, 2)], 1, [17, 41], [[16, 17, 41]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 41]]⟩,
  ⟨[(1, 4)], 2, [20, 38], [[19, 20, 42], [35, 38, 42]]⟩,
  ⟨[], 1, [37, 44], [[37, 38, 44]]⟩,
  ⟨[(4, 5)], 1, [4, 5], [[4, 5, 37]]⟩,
  ⟨[(1, 6)], 1, [33, 34], [[33, 34, 36]]⟩,
  ⟨[(5, 7)], 2, [3, 8], [[8, 9, 33], [3, 4, 9]]⟩,
  ⟨[(1, 7)], 1, [6, 45], [[5, 6, 45]]⟩,
  ⟨[(4, 7)], 2, [46, 47], [[43, 45, 47], [43, 44, 46]]⟩,
  ⟨[(4, 8)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(4, 8)], 2, [31], [[31, 32, 47]]⟩,
  ⟨[(2, 7), (5, 8)], 2, [12, 13], [[13, 14, 34], [12, 14, 17]]⟩,
  ⟨[(2, 8)], 1, [39, 40], [[39, 40, 46]]⟩,
  ⟨[(3, 8)], 2, [18, 22], [[18, 20, 23], [22, 23, 40]]⟩,
  ⟨[(3, 9)], 1, [27, 28], [[27, 28, 39]]⟩,
  ⟨[(3, 10)], 2, [21, 24], [[21, 22, 25], [24, 25, 27]]⟩,
  ⟨[(1, 9), (2, 10)], 2, [7, 10], [[7, 8, 11], [10, 11, 13]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [26, 29], [[29, 30, 31], [26, 28, 30]]⟩,
  ⟨[(0, 4), (1, 6), (2, 3), (3, 5), (4, 7), (5, 7), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[265, 17, 4494473, 70793, 17545, 33, 287609993, 1086601, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [14], [], [], [19], [], [2], [], [2, 3], [], [], [], [11], [], [27], [], [], [], [7], [], [4], [], [4, 5], [], [], [1], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [18, 19], [2, 3, 10], [2, 3, 10, 11, 18, 19, 20, 25, 26], [2, 3, 10, 18, 19, 20], [21], [2, 3, 10, 11, 18, 19, 20, 23, 24, 25, 26, 27], [4, 5, 6], [7, 8], [11, 26], [23, 27], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 10, 11, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [14, 17], [4, 5, 6, 7, 8, 9], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0809


open D0809
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0809
namespace Bench.D1618
namespace D1618
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 12), (1, 15), (1, 20), (2, 3), (2, 15), (2, 17), (3, 4), (3, 17), (4, 5), (4, 16), (4, 17), (5, 6), (5, 13), (5, 16), (6, 7), (6, 13), (7, 8), (7, 12), (7, 13), (7, 14), (8, 9), (8, 14), (9, 10), (9, 14), (9, 19), (10, 11), (10, 18), (10, 19), (11, 18), (11, 20), (12, 13), (12, 14), (12, 15), (12, 18), (12, 19), (12, 20), (13, 15), (13, 16), (14, 19), (15, 16), (15, 17), (16, 17), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 33], [[1, 2, 33]]⟩,
  ⟨[], 1, [32, 47], [[32, 33, 47]]⟩,
  ⟨[(0, 2)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[(0, 2)], 2, [4, 37], [[4, 6, 39], [37, 39, 47]]⟩,
  ⟨[(1, 3)], 1, [29, 30], [[29, 30, 32]]⟩,
  ⟨[(1, 3)], 2, [31, 38], [[30, 31, 46], [37, 38, 46]]⟩,
  ⟨[], 1, [35, 42], [[35, 38, 42]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 42]]⟩,
  ⟨[(5, 6)], 1, [24, 25], [[24, 25, 27]]⟩,
  ⟨[(4, 6)], 2, [20, 21], [[20, 23, 25], [21, 23, 35]]⟩,
  ⟨[(3, 6), (5, 7)], 2, [26], [[26, 28, 31]]⟩,
  ⟨[(2, 6)], 1, [5, 36], [[4, 5, 36]]⟩,
  ⟨[(5, 6)], 2, [22, 40], [[34, 36, 40], [21, 22, 34]]⟩,
  ⟨[(5, 7)], 1, [3, 8], [[3, 5, 8]]⟩,
  ⟨[], 1, [9, 44], [[8, 9, 44]]⟩,
  ⟨[(5, 8)], 2, [41, 45], [[43, 44, 45], [40, 41, 43]]⟩,
  ⟨[], 1, [13, 14], [[13, 14, 45]]⟩,
  ⟨[(8, 10)], 2, [12, 16], [[12, 13, 17], [16, 17, 41]]⟩,
  ⟨[(5, 9), (8, 10)], 2, [7, 10], [[10, 11, 14], [7, 9, 11]]⟩,
  ⟨[(6, 9), (8, 10)], 2, [15, 18], [[15, 16, 19], [18, 19, 22]]⟩,
  ⟨[(1, 7), (2, 6), (3, 8), (4, 5), (5, 9), (6, 10), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 70793, 8688777, 33, 9353, 521, 1158976649, 286561417, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [25], [], [10], [], [], [3], [], [], [2, 3], [], [], [4], [], [0], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [0, 1], [], [], [15], [], [15, 17], [], [], [], [14], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19], [23, 25], [2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 5], [15, 17, 18], [2, 3, 6, 7, 9, 10], [9, 10], [2, 3, 6], [14, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1618


open D1618
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1618
namespace Bench.D1622
namespace D1622
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 18), (2, 19), (3, 4), (3, 16), (3, 18), (4, 5), (4, 16), (5, 6), (5, 14), (5, 15), (5, 16), (6, 7), (6, 12), (6, 14), (7, 8), (7, 12), (8, 9), (8, 12), (8, 17), (9, 10), (9, 17), (10, 11), (10, 13), (10, 17), (11, 13), (11, 15), (11, 20), (12, 13), (12, 14), (12, 17), (13, 14), (13, 15), (13, 17), (14, 15), (15, 16), (15, 18), (15, 19), (15, 20), (16, 18), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 33], [[1, 2, 33]]⟩,
  ⟨[], 1, [32, 44], [[32, 33, 44]]⟩,
  ⟨[], 1, [43, 47], [[43, 44, 47]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 47], [0, 2, 5]]⟩,
  ⟨[(1, 3)], 1, [31, 38], [[31, 32, 38]]⟩,
  ⟨[], 1, [37, 40], [[37, 38, 40]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 40]]⟩,
  ⟨[(0, 6)], 1, [42, 46], [[42, 43, 46]]⟩,
  ⟨[(0, 7)], 2, [17, 45], [[16, 17, 41], [41, 42, 45]]⟩,
  ⟨[(0, 6), (1, 7)], 2, [3, 7], [[7, 8, 46], [3, 4, 8]]⟩,
  ⟨[(1, 6)], 2, [6, 10], [[6, 7, 11], [10, 11, 45]]⟩,
  ⟨[(4, 7)], 1, [34, 35], [[34, 35, 37]]⟩,
  ⟨[(5, 7)], 2, [14, 19], [[19, 20, 35], [14, 15, 20]]⟩,
  ⟨[(0, 7), (4, 8)], 2, [9, 12], [[12, 13, 17], [9, 10, 13]]⟩,
  ⟨[(5, 8)], 1, [36, 39], [[34, 36, 39]]⟩,
  ⟨[(3, 8)], 2, [28, 30], [[29, 30, 39], [28, 29, 31]]⟩,
  ⟨[(3, 9)], 1, [24, 25], [[24, 25, 36]]⟩,
  ⟨[(4, 10)], 2, [18, 21], [[18, 19, 22], [21, 22, 24]]⟩,
  ⟨[(3, 9), (4, 10)], 2, [23, 26], [[26, 27, 30], [23, 25, 27]]⟩,
  ⟨[(0, 2), (2, 6), (3, 7), (4, 5), (5, 6), (6, 7), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[545353, 614748745, 37449, 70217, 1097, 35934793, 137, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [24], [], [], [16], [], [], [13], [], [9], [], [], [], [8, 9], [], [], [11], [], [2], [], [2, 3], [], [], [1], [], [], [0, 1], [6], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 7], [10, 11], [2, 3, 4], [0, 1, 2, 3, 4, 5, 7, 10, 11, 12], [0, 1, 2, 3, 4, 5, 7, 10, 11, 12, 20, 21], [0, 1, 5], [20], [8, 9, 17], [8, 9, 13, 14, 17, 18], [8, 9, 13, 14, 15, 16, 17, 18, 19], [8, 9, 13, 14, 15, 16, 17, 18, 19, 23, 24, 25], [13, 14], [15, 16], [23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1622


open D1622
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1622
namespace Bench.D1659
namespace D1659
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 14), (1, 20), (2, 3), (2, 14), (2, 19), (3, 4), (3, 19), (4, 5), (4, 18), (4, 19), (5, 6), (5, 18), (6, 7), (6, 12), (6, 13), (6, 18), (7, 8), (7, 13), (7, 15), (8, 9), (8, 15), (9, 10), (9, 15), (9, 16), (9, 17), (10, 11), (10, 17), (11, 17), (11, 20), (12, 13), (12, 14), (12, 18), (12, 19), (13, 14), (13, 15), (13, 16), (14, 16), (14, 17), (14, 19), (14, 20), (15, 16), (16, 17), (17, 20), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [40, 41, 45], [[40, 41, 45]]⟩,
  ⟨[(0, 2)], 1, [37, 39], [[37, 39, 40]]⟩,
  ⟨[(0, 3)], 1, [27, 28], [[27, 28, 45]]⟩,
  ⟨[(0, 4)], 2, [26, 38], [[26, 27, 44], [38, 39, 44]]⟩,
  ⟨[(0, 4)], 1, [25, 30], [[25, 28, 30]]⟩,
  ⟨[(1, 5)], 1, [43, 46], [[41, 43, 46]]⟩,
  ⟨[(1, 5)], 2, [29, 32], [[31, 32, 46], [29, 30, 31]]⟩,
  ⟨[(0, 6)], 1, [21, 22], [[21, 22, 38]]⟩,
  ⟨[(6, 7)], 1, [16, 18], [[16, 18, 21]]⟩,
  ⟨[(2, 7)], 2, [17, 34], [[17, 18, 33], [33, 34, 37]]⟩,
  ⟨[(3, 7), (6, 8)], 2, [20, 23], [[20, 22, 24], [23, 24, 26]]⟩,
  ⟨[(0, 8)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(1, 7)], 2, [0, 4], [[0, 2, 5], [4, 5, 43]]⟩,
  ⟨[(6, 8)], 1, [36, 42], [[34, 36, 42]]⟩,
  ⟨[(6, 8)], 2, [3, 8], [[7, 8, 42], [3, 4, 7]]⟩,
  ⟨[(3, 8), (6, 9)], 2, [19, 47], [[35, 36, 47], [17, 19, 35]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 47]]⟩,
  ⟨[(6, 9)], 2, [6, 9], [[9, 10, 13], [6, 8, 10]]⟩,
  ⟨[(6, 9), (8, 10)], 2, [11, 14], [[11, 12, 15], [14, 15, 19]]⟩,
  ⟨[(0, 7), (1, 3), (2, 6), (3, 8), (4, 9), (5, 10), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[150089, 281161, 17, 4278857, 143739465, 277957193, 4681, 265, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [10], [], [8], [], [], [3], [], [], [2, 3], [], [0], [], [], [], [0, 1], [], [17], [], [], [13], [], [13, 14], [], [], [], [22], [20, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 6], [0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16], [17, 18], [13, 14, 17, 18, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 23, 24, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 23, 24, 25, 26, 27], [7, 8], [10, 11], [13, 14, 23], [25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 21, 23, 24, 25, 26, 27], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1659


open D1659
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1659
noncomputable def D0430seed1_0 := weave 18 Bench.D0430.init Bench.D0444.init
noncomputable def D0430seed1_1 := weave 18 Bench.D0445.init Bench.D0807.init
noncomputable def D0430seed1_2 := weave 18 Bench.D0809.init Bench.D1618.init
noncomputable def D0430seed1_3 := weave 18 Bench.D1622.init Bench.D1659.init
noncomputable def D0430seed2_0 := weave 19 D0430seed1_0 D0430seed1_1
noncomputable def D0430seed2_1 := weave 19 D0430seed1_2 D0430seed1_3
noncomputable def D0430seed3_0 := weave 20 D0430seed2_0 D0430seed2_1
theorem D0430v0 : Verified Wide12x3.dims Wide12x3.wires D0430seed3_0 0 D0430seed3_0 := start _ _ _
theorem D0430ck8 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 8 D0430seed3_0 = true := by decide +kernel
theorem D0430v8 : Verified Wide12x3.dims Wide12x3.wires D0430seed3_0 8 (validMask Wide12x3.dims) := chunk_verified (n:=8) Wide12x3.good Wide12x3.perm D0430v0 D0430ck8
theorem D0430split3_0 : Full Wide12x2.dims Wide12x2.wires D0430seed2_0 8 ∧ Full Wide12x2.dims Wide12x2.wires D0430seed2_1 8 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0430v8
theorem D0430split2_0 : Full Wide12x1.dims Wide12x1.wires D0430seed1_0 8 ∧ Full Wide12x1.dims Wide12x1.wires D0430seed1_1 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0430split3_0.1
theorem D0430split2_1 : Full Wide12x1.dims Wide12x1.wires D0430seed1_2 8 ∧ Full Wide12x1.dims Wide12x1.wires D0430seed1_3 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0430split3_0.2
theorem D0430split1_0 : Full gs net Bench.D0430.init 8 ∧ Full gs net Bench.D0444.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0430split2_0.1
theorem D0430split1_1 : Full gs net Bench.D0445.init 8 ∧ Full gs net Bench.D0807.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0430split2_0.2
theorem D0430split1_2 : Full gs net Bench.D0809.init 8 ∧ Full gs net Bench.D1618.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0430split2_1.1
theorem D0430split1_3 : Full gs net Bench.D1622.init 8 ∧ Full gs net Bench.D1659.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0430split2_1.2
theorem Bench.D0430.result : Certified Bench.D0430.D0430.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0430.program_ok routing D0430split1_0.1
#print axioms Bench.D0430.result
theorem Bench.D0444.result : Certified Bench.D0444.D0444.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0444.program_ok routing D0430split1_0.2
#print axioms Bench.D0444.result
theorem Bench.D0445.result : Certified Bench.D0445.D0445.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0445.program_ok routing D0430split1_1.1
#print axioms Bench.D0445.result
theorem Bench.D0807.result : Certified Bench.D0807.D0807.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0807.program_ok routing D0430split1_1.2
#print axioms Bench.D0807.result
theorem Bench.D0809.result : Certified Bench.D0809.D0809.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0809.program_ok routing D0430split1_2.1
#print axioms Bench.D0809.result
theorem Bench.D1618.result : Certified Bench.D1618.D1618.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1618.program_ok routing D0430split1_2.2
#print axioms Bench.D1618.result
theorem Bench.D1622.result : Certified Bench.D1622.D1622.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1622.program_ok routing D0430split1_3.1
#print axioms Bench.D1622.result
theorem Bench.D1659.result : Certified Bench.D1659.D1659.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1659.program_ok routing D0430split1_3.2
#print axioms Bench.D1659.result
