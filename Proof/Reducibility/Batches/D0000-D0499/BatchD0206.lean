import Wide11x2
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D0206
namespace D0206
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 12), (1, 2), (1, 12), (1, 17), (1, 19), (2, 3), (2, 13), (2, 17), (3, 4), (3, 13), (4, 5), (4, 13), (4, 14), (5, 6), (5, 14), (6, 7), (6, 14), (6, 16), (7, 8), (7, 16), (8, 9), (8, 15), (8, 16), (9, 10), (9, 15), (10, 12), (10, 15), (11, 12), (11, 14), (11, 15), (11, 16), (11, 18), (11, 19), (12, 15), (12, 19), (13, 14), (13, 17), (13, 18), (14, 16), (14, 18), (15, 16), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 27], [[1, 2, 27]]⟩,
  ⟨[], 1, [28, 35], [[27, 28, 35]]⟩,
  ⟨[], 1, [29, 31], [[29, 31, 35]]⟩,
  ⟨[(2, 3)], 1, [34, 36], [[29, 34, 36]]⟩,
  ⟨[(0, 3)], 2, [0, 6], [[4, 6, 36], [0, 2, 4]]⟩,
  ⟨[(0, 4)], 1, [33, 45], [[33, 34, 45]]⟩,
  ⟨[(0, 4)], 2, [5, 43], [[43, 44, 45], [5, 6, 44]]⟩,
  ⟨[(0, 5)], 1, [30, 41], [[30, 33, 41]]⟩,
  ⟨[(0, 5)], 2, [37, 38], [[38, 39, 43], [37, 39, 41]]⟩,
  ⟨[(4, 5)], 2, [3, 8], [[8, 9, 38], [3, 5, 9]]⟩,
  ⟨[(0, 5), (2, 6)], 2, [40, 42], [[31, 32, 42], [30, 32, 40]]⟩,
  ⟨[(1, 6)], 1, [25, 26], [[25, 26, 28]]⟩,
  ⟨[(1, 6)], 2, [22, 24], [[22, 23, 26], [23, 24, 42]]⟩,
  ⟨[(4, 7)], 1, [13, 14], [[13, 14, 37]]⟩,
  ⟨[(2, 8)], 2, [7, 10], [[10, 11, 13], [7, 8, 11]]⟩,
  ⟨[(2, 8)], 1, [12, 16], [[12, 14, 16]]⟩,
  ⟨[(5, 8)], 2, [15, 19], [[18, 19, 40], [15, 16, 18]]⟩,
  ⟨[(4, 8)], 2, [17, 20], [[17, 19, 21], [20, 21, 24]]⟩,
  ⟨[(0, 3), (1, 3), (2, 7), (3, 7), (4, 5), (6, 8), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[536870916, 4, 265, 17545, 9606281, 562313, 33, 9126805508, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [22], [], [], [], [], [14], [], [6], [], [5, 6], [], [], [4], [], [3, 4], [], [], [0], [], [], [0, 1], [], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [8, 10], [], [5, 6, 7, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [], [21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [21, 22], [5, 6, 7], [13, 14], [13, 14, 15, 18, 19, 20, 21, 22, 23], [2, 3, 4], [5, 6, 7, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23], [0, 1, 9], [18, 19, 20, 21, 22, 23], [19], [20, 21, 22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0206


open D0206
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0206
namespace Bench.D0348
namespace D0348
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 14), (1, 2), (1, 13), (1, 14), (2, 3), (2, 13), (3, 4), (3, 13), (3, 16), (4, 5), (4, 12), (4, 16), (5, 6), (5, 12), (6, 7), (6, 11), (6, 12), (7, 8), (7, 11), (8, 9), (8, 11), (8, 15), (9, 10), (9, 15), (9, 18), (10, 14), (10, 18), (10, 19), (11, 12), (11, 15), (12, 15), (12, 16), (12, 17), (13, 14), (13, 16), (14, 16), (14, 19), (15, 17), (15, 18), (16, 17), (16, 19), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 41], [[33, 34, 41]]⟩,
  ⟨[(1, 2)], 1, [32, 39], [[32, 34, 39]]⟩,
  ⟨[(1, 3)], 1, [42, 44], [[41, 42, 44]]⟩,
  ⟨[(1, 3)], 2, [40, 45], [[39, 40, 43], [43, 44, 45]]⟩,
  ⟨[(1, 4)], 1, [37, 38], [[37, 38, 42]]⟩,
  ⟨[(1, 4)], 2, [27, 28], [[27, 29, 38], [28, 29, 45]]⟩,
  ⟨[(4, 5)], 1, [2], [[1, 2, 27]]⟩,
  ⟨[(1, 5)], 1, [35, 36], [[35, 36, 37]]⟩,
  ⟨[(1, 6)], 2, [0, 4], [[0, 2, 5], [4, 5, 35]]⟩,
  ⟨[(3, 5), (4, 6)], 2, [24, 25], [[25, 26, 40], [24, 26, 28]]⟩,
  ⟨[(0, 6)], 1, [12, 13], [[12, 13, 33]]⟩,
  ⟨[(1, 6)], 2, [8, 9], [[8, 10, 13], [9, 10, 36]]⟩,
  ⟨[(4, 6)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 7)], 1, [21, 23], [[21, 23, 25]]⟩,
  ⟨[(2, 7)], 2, [22, 30], [[30, 31, 32], [22, 23, 31]]⟩,
  ⟨[(1, 8)], 1, [11, 15], [[11, 12, 15]]⟩,
  ⟨[(1, 8)], 2, [14, 17], [[14, 15, 18], [17, 18, 30]]⟩,
  ⟨[(7, 8)], 2, [16, 19], [[19, 20, 22], [16, 17, 20]]⟩,
  ⟨[(0, 3), (1, 6), (2, 3), (3, 4), (4, 6), (5, 7), (6, 8), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[149833, 4425, 17, 4, 8997193, 1097, 17179873609, 69814601, 556353865],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [15], [], [8], [], [8, 9], [], [], [], [10], [], [4], [], [], [2, 4], [], [1], [], [0, 1], [], [], [7], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26], [14], [], [2, 3, 4], [0, 1, 6], [0, 1, 2, 3, 4, 5, 6], [10, 12], [], [15, 16], [8, 9, 11], [8, 9, 11, 15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 25], [7, 13], [10, 12, 26], [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 20, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 13, 22, 25], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 20, 22, 23, 25], [14, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0348


open D0348
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0348
namespace Bench.D0425
namespace D0425
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 15), (1, 2), (1, 13), (1, 15), (2, 3), (2, 13), (3, 4), (3, 13), (3, 16), (4, 5), (4, 16), (5, 6), (5, 11), (5, 16), (6, 7), (6, 11), (7, 8), (7, 11), (7, 12), (8, 9), (8, 12), (9, 10), (9, 12), (9, 14), (10, 14), (10, 15), (10, 17), (11, 12), (11, 14), (11, 16), (11, 18), (12, 14), (13, 15), (13, 16), (13, 19), (14, 17), (14, 18), (15, 17), (15, 19), (16, 18), (16, 19), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 27], [[1, 2, 27]]⟩,
  ⟨[], 1, [28, 39], [[27, 28, 39]]⟩,
  ⟨[(0, 2)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 3)], 1, [40, 44], [[39, 40, 44]]⟩,
  ⟨[(0, 4)], 2, [4, 36], [[34, 36, 40], [4, 5, 34]]⟩,
  ⟨[(0, 4)], 1, [43, 45], [[43, 44, 45]]⟩,
  ⟨[(0, 4)], 2, [35, 41], [[41, 42, 45], [35, 36, 42]]⟩,
  ⟨[(0, 4), (1, 5)], 2, [26, 38], [[26, 28, 37], [37, 38, 43]]⟩,
  ⟨[(3, 5)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(0, 5)], 2, [6, 10], [[6, 7, 9], [9, 10, 35]]⟩,
  ⟨[(1, 5), (3, 6)], 2, [30, 31], [[31, 32, 41], [30, 32, 38]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 31]]⟩,
  ⟨[(3, 6)], 2, [8, 11], [[11, 12, 15], [8, 10, 12]]⟩,
  ⟨[(4, 7)], 1, [23, 25], [[23, 25, 26]]⟩,
  ⟨[(5, 7)], 2, [24, 29], [[24, 25, 33], [29, 30, 33]]⟩,
  ⟨[(7, 8)], 1, [21, 22], [[21, 22, 24]]⟩,
  ⟨[(7, 8)], 2, [18, 19], [[18, 20, 22], [19, 20, 29]]⟩,
  ⟨[(3, 8)], 2, [13, 16], [[13, 14, 17], [16, 17, 19]]⟩,
  ⟨[(0, 2), (1, 2), (3, 6), (5, 8), (6, 9), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 1124681, 17, 35989833, 4, 1097, 279259465, 4294986057, 68719476753],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [24], [], [15], [], [13, 15], [], [], [9], [], [], [8, 9], [], [0], [], [0, 1], [], [], [2], [], [2, 4], [], [7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [0, 1, 3], [0, 1, 2, 3, 4, 5, 6], [8, 9, 10], [], [2, 4, 5], [22, 24], [13, 14, 15], [], [7, 16], [0, 1, 2, 3, 4, 5, 6, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [21, 22, 24], [8, 9, 10, 11], [13, 14, 15, 19], [0, 1, 2, 3, 4, 5, 6, 7, 12, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [8, 9, 10, 11, 13, 14, 15, 18, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0425


open D0425
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0425
namespace Bench.D0426
namespace D0426
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 16), (1, 2), (1, 15), (1, 16), (2, 3), (2, 15), (3, 4), (3, 14), (3, 15), (4, 5), (4, 11), (4, 14), (5, 6), (5, 11), (6, 7), (6, 11), (6, 13), (7, 8), (7, 13), (8, 9), (8, 12), (8, 13), (9, 10), (9, 12), (10, 12), (10, 16), (10, 17), (11, 13), (11, 14), (12, 13), (12, 17), (12, 18), (13, 14), (13, 18), (14, 15), (14, 18), (14, 19), (15, 16), (15, 19), (16, 17), (16, 19), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [43, 44, 45], [[43, 44, 45]]⟩,
  ⟨[(1, 2)], 1, [41, 42], [[41, 42, 44]]⟩,
  ⟨[], 1, [39, 40], [[39, 40, 42]]⟩,
  ⟨[(1, 3)], 2, [36, 37], [[36, 38, 40], [37, 38, 45]]⟩,
  ⟨[(2, 4)], 1, [27, 28], [[27, 28, 41]]⟩,
  ⟨[(4, 5)], 1, [2], [[1, 2, 27]]⟩,
  ⟨[(1, 4)], 2, [0, 4], [[0, 2, 5], [4, 5, 39]]⟩,
  ⟨[(0, 4), (1, 5)], 2, [26, 33], [[26, 28, 32], [32, 33, 43]]⟩,
  ⟨[(2, 4)], 2, [31, 34], [[31, 33, 35], [34, 35, 37]]⟩,
  ⟨[(1, 5)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(3, 5)], 2, [6, 9], [[6, 7, 10], [9, 10, 36]]⟩,
  ⟨[], 1, [8, 13], [[8, 9, 13]]⟩,
  ⟨[(1, 6)], 2, [12, 29], [[12, 13, 30], [29, 30, 34]]⟩,
  ⟨[(2, 7)], 1, [24, 25], [[24, 25, 26]]⟩,
  ⟨[(4, 7)], 2, [21, 23], [[22, 23, 31], [21, 22, 25]]⟩,
  ⟨[(2, 8)], 1, [17, 18], [[17, 18, 29]]⟩,
  ⟨[(2, 8)], 2, [16, 19], [[16, 18, 20], [19, 20, 23]]⟩,
  ⟨[(2, 8), (6, 9)], 2, [11, 14], [[14, 15, 17], [11, 12, 15]]⟩,
  ⟨[(1, 3), (2, 5), (4, 8), (5, 9), (6, 9), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4425, 4802889, 280905, 585, 17, 4, 287918409, 8594737481, 274877907529],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [18], [], [13], [], [], [11, 13], [], [], [10], [], [1], [], [0, 1], [], [], [2], [], [], [2, 3], [], [6], [6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26], [], [0, 1, 4], [8, 10], [2, 3, 5], [6, 7, 16], [], [0, 1, 4, 8, 9, 10], [2, 3, 5, 14], [11, 12, 13], [0, 1, 2, 3, 4, 5, 8, 9, 10, 14, 15], [], [18, 19], [11, 12, 13, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26], [11, 12, 13, 18, 19, 22, 24], [6, 7, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 23, 26], [0, 1, 2, 3, 4, 5, 8, 9, 10, 14, 15, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0426


open D0426
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0426
noncomputable def D0206seed1_0 := weave 16 Bench.D0206.init Bench.D0348.init
noncomputable def D0206seed1_1 := weave 16 Bench.D0425.init Bench.D0426.init
noncomputable def D0206seed2_0 := weave 17 D0206seed1_0 D0206seed1_1
theorem D0206v0 : Verified Wide11x2.dims Wide11x2.wires D0206seed2_0 0 D0206seed2_0 := start _ _ _
theorem D0206ck5 : checkChunk Wide11x2.dims Wide11x2.wires (validMask Wide11x2.dims) 5 D0206seed2_0 = true := by decide +kernel
theorem D0206v5 : Verified Wide11x2.dims Wide11x2.wires D0206seed2_0 5 (validMask Wide11x2.dims) := chunk_verified (n:=5) Wide11x2.good Wide11x2.perm D0206v0 D0206ck5
theorem D0206split2_0 : Full Wide11x1.dims Wide11x1.wires D0206seed1_0 5 ∧ Full Wide11x1.dims Wide11x1.wires D0206seed1_1 5 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0206v5
theorem D0206split1_0 : Full gs net Bench.D0206.init 5 ∧ Full gs net Bench.D0348.init 5 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0206split2_0.1
theorem D0206split1_1 : Full gs net Bench.D0425.init 5 ∧ Full gs net Bench.D0426.init 5 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0206split2_0.2
theorem Bench.D0206.result : Certified Bench.D0206.D0206.patch 5 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0206.program_ok routing D0206split1_0.1
#print axioms Bench.D0206.result
theorem Bench.D0348.result : Certified Bench.D0348.D0348.patch 5 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0348.program_ok routing D0206split1_0.2
#print axioms Bench.D0348.result
theorem Bench.D0425.result : Certified Bench.D0425.D0425.patch 5 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0425.program_ok routing D0206split1_1.1
#print axioms Bench.D0425.result
theorem Bench.D0426.result : Certified Bench.D0426.D0426.patch 5 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0426.program_ok routing D0206split1_1.2
#print axioms Bench.D0426.result
