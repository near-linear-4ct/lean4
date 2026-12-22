import Wide11x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D0142
namespace D0142
noncomputable def patch : Patch := ⟨11, 7, [(0, 1), (0, 10), (0, 13), (1, 2), (1, 13), (1, 15), (2, 3), (2, 15), (3, 4), (3, 12), (3, 15), (4, 5), (4, 12), (5, 6), (5, 11), (5, 12), (6, 7), (6, 11), (6, 16), (7, 8), (7, 16), (8, 9), (8, 14), (8, 16), (9, 10), (9, 14), (10, 13), (10, 14), (11, 12), (11, 15), (11, 16), (11, 17), (12, 15), (13, 14), (13, 15), (13, 17), (14, 16), (14, 17), (15, 17), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 26], [[1, 2, 26]]⟩,
  ⟨[(0, 1)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[], 1, [5, 34], [[4, 5, 34]]⟩,
  ⟨[], 1, [35, 38], [[34, 35, 38]]⟩,
  ⟨[(0, 4)], 2, [27, 37], [[33, 35, 37], [26, 27, 33]]⟩,
  ⟨[], 1, [36, 39], [[36, 37, 39]]⟩,
  ⟨[(0, 4)], 2, [29, 30], [[29, 31, 38], [30, 31, 39]]⟩,
  ⟨[(0, 5)], 1, [22, 23], [[22, 23, 36]]⟩,
  ⟨[], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[(0, 6)], 2, [16, 17], [[17, 18, 30], [16, 18, 20]]⟩,
  ⟨[(4, 7)], 1, [28, 32], [[28, 29, 32]]⟩,
  ⟨[(4, 8)], 2, [13, 15], [[13, 14, 17], [14, 15, 28]]⟩,
  ⟨[(3, 7), (5, 8)], 2, [21, 24], [[21, 22, 25], [24, 25, 27]]⟩,
  ⟨[(4, 8)], 1, [9, 10], [[9, 10, 32]]⟩,
  ⟨[(2, 8)], 2, [3, 6], [[6, 7, 10], [3, 5, 7]]⟩,
  ⟨[(2, 8), (5, 9)], 2, [8, 11], [[8, 9, 12], [11, 12, 15]]⟩,
  ⟨[(0, 1), (1, 2), (2, 5), (3, 8), (4, 9), (5, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 585, 4, 4794697, 33, 272713, 2147502409],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [], [], [21], [], [], [3], [], [], [2, 3], [], [0], [], [], [0, 1], [], [7], [], [], [11], [], [], [11, 12], [], [5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [5, 6], [0, 1, 8], [0, 1, 2, 3, 4, 8, 9], [7, 10], [], [2, 3, 4], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21], [20, 21], [0, 1, 2, 3, 4, 8, 9, 14, 19, 20, 21], [11, 12, 13], [7, 10, 11, 12, 13, 15, 16], [0, 1, 2, 3, 4, 8, 9, 14], [7, 10, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0142


open D0142
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0142
namespace Bench.D0291
namespace D0291
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 16), (3, 4), (3, 14), (3, 16), (4, 5), (4, 13), (4, 14), (5, 6), (5, 11), (5, 13), (6, 7), (6, 11), (7, 8), (7, 11), (7, 12), (7, 15), (8, 9), (8, 12), (9, 10), (9, 12), (9, 17), (10, 17), (10, 18), (11, 13), (11, 15), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 15), (14, 15), (14, 16), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [30, 31, 37], [[30, 31, 37]]⟩,
  ⟨[], 1, [36, 38], [[36, 37, 38]]⟩,
  ⟨[(0, 3)], 1, [15, 16], [[15, 16, 30]]⟩,
  ⟨[(2, 3)], 2, [11, 13], [[12, 13, 36], [11, 12, 16]]⟩,
  ⟨[(0, 4)], 1, [32, 33], [[32, 33, 38]]⟩,
  ⟨[(1, 4)], 2, [20, 21], [[20, 22, 31], [21, 22, 33]]⟩,
  ⟨[(2, 5)], 2, [14, 17], [[14, 15, 18], [17, 18, 20]]⟩,
  ⟨[(1, 5)], 1, [34, 39], [[32, 34, 39]]⟩,
  ⟨[(0, 5)], 2, [8, 10], [[8, 9, 13], [9, 10, 39]]⟩,
  ⟨[(2, 6)], 1, [19, 24], [[19, 21, 24]]⟩,
  ⟨[], 1, [23, 26], [[23, 24, 26]]⟩,
  ⟨[(0, 7)], 2, [27, 40], [[34, 35, 40], [26, 27, 35]]⟩,
  ⟨[], 1, [41, 42], [[40, 41, 42]]⟩,
  ⟨[(7, 8)], 2, [25, 29], [[28, 29, 42], [25, 27, 28]]⟩,
  ⟨[], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(7, 8)], 2, [0, 4], [[4, 5, 41], [0, 2, 5]]⟩,
  ⟨[(2, 8)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(0, 2), (1, 8), (2, 9), (3, 5), (4, 5), (6, 8), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[35145, 2246985, 4425, 585, 4344137, 17, 143280457, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [3], [], [0], [], [], [0, 1], [], [], [12], [], [], [21], [], [15], [], [15, 16], [], [], [], [11], [], [10, 11], [], [6], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [21, 22], [15, 16, 17], [12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [18], [0, 1, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [9, 10, 11], [12, 20], [15, 16, 17, 21, 22, 24], [12, 15, 16, 17, 20, 21, 22, 23, 24], [0, 1, 13], [0, 1, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [2, 3], [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0291


open D0291
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0291
namespace Bench.D0293
namespace D0293
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 16), (2, 17), (3, 4), (3, 16), (4, 5), (4, 14), (4, 16), (5, 6), (5, 13), (5, 14), (6, 7), (6, 12), (6, 13), (7, 8), (7, 12), (8, 9), (8, 11), (8, 12), (9, 10), (9, 11), (9, 15), (10, 15), (10, 18), (11, 12), (11, 13), (11, 14), (11, 15), (11, 16), (12, 13), (13, 14), (14, 16), (15, 16), (15, 17), (15, 18), (16, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [12, 13, 37], [[12, 13, 37]]⟩,
  ⟨[], 1, [32, 34], [[32, 34, 37]]⟩,
  ⟨[(2, 3)], 1, [31, 36], [[31, 32, 36]]⟩,
  ⟨[(0, 3)], 2, [11, 15], [[11, 12, 16], [15, 16, 36]]⟩,
  ⟨[(2, 4)], 1, [33, 38], [[33, 34, 38]]⟩,
  ⟨[(4, 5)], 1, [26, 27], [[26, 27, 33]]⟩,
  ⟨[], 1, [25, 28], [[25, 27, 28]]⟩,
  ⟨[], 1, [29, 40], [[28, 29, 40]]⟩,
  ⟨[(4, 7)], 2, [41, 42], [[39, 40, 42], [38, 39, 41]]⟩,
  ⟨[(4, 8)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(4, 7)], 2, [0, 4], [[0, 2, 5], [4, 5, 42]]⟩,
  ⟨[(4, 7)], 2, [3, 7], [[3, 4, 8], [7, 8, 41]]⟩,
  ⟨[(1, 7)], 2, [6, 9], [[9, 10, 13], [6, 7, 10]]⟩,
  ⟨[(0, 8)], 1, [30, 35], [[30, 31, 35]]⟩,
  ⟨[(2, 8)], 2, [14, 18], [[14, 15, 19], [18, 19, 35]]⟩,
  ⟨[(2, 8), (5, 9)], 2, [22, 24], [[22, 23, 26], [23, 24, 30]]⟩,
  ⟨[(5, 8)], 2, [17, 20], [[20, 21, 24], [17, 18, 21]]⟩,
  ⟨[(0, 4), (2, 7), (3, 4), (5, 7), (6, 8), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9587273, 281161, 35401, 4681, 139610697, 137, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [11], [], [], [9], [], [8], [], [], [7, 8], [], [], [20], [], [], [4], [], [1], [], [], [0, 1], [], [2], [], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 3], [0, 1, 3, 4, 5, 6], [0, 1, 3, 4, 5, 6, 20, 21, 22], [2, 18], [0, 1, 3, 4, 5, 6, 7, 8, 20, 21, 22, 23, 24], [4, 5], [20, 21], [7, 8, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 19, 20, 21, 22, 23, 24], [9, 10], [11, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0293


open D0293
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0293
namespace Bench.D0315
namespace D0315
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 16), (1, 2), (1, 16), (1, 17), (2, 3), (2, 17), (2, 18), (3, 4), (3, 15), (3, 18), (4, 5), (4, 14), (4, 15), (5, 6), (5, 14), (6, 7), (6, 13), (6, 14), (7, 8), (7, 13), (8, 9), (8, 12), (8, 13), (9, 10), (9, 12), (10, 12), (10, 16), (11, 12), (11, 15), (11, 16), (11, 17), (11, 18), (12, 13), (12, 15), (12, 16), (13, 14), (13, 15), (14, 15), (15, 18), (16, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [29, 30, 35], [[29, 30, 35]]⟩,
  ⟨[(0, 2)], 1, [31, 36], [[29, 31, 36]]⟩,
  ⟨[(2, 3)], 1, [32, 41], [[31, 32, 41]]⟩,
  ⟨[(1, 4)], 2, [40, 42], [[30, 33, 40], [32, 33, 42]]⟩,
  ⟨[(2, 4)], 1, [27, 28], [[27, 28, 36]]⟩,
  ⟨[], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(1, 4)], 2, [0, 5], [[4, 5, 41], [0, 2, 4]]⟩,
  ⟨[(2, 4)], 2, [3, 8], [[3, 5, 7], [7, 8, 42]]⟩,
  ⟨[(3, 4)], 2, [6, 10], [[6, 8, 11], [10, 11, 40]]⟩,
  ⟨[(0, 5)], 1, [34, 38], [[34, 35, 38]]⟩,
  ⟨[(0, 6)], 1, [9, 14], [[9, 10, 14]]⟩,
  ⟨[(0, 6)], 2, [13, 37], [[13, 14, 39], [37, 38, 39]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 37]]⟩,
  ⟨[(6, 7)], 2, [12, 15], [[15, 16, 19], [12, 13, 16]]⟩,
  ⟨[(5, 8)], 1, [23, 24], [[23, 24, 34]]⟩,
  ⟨[(1, 9)], 2, [22, 25], [[22, 23, 26], [25, 26, 27]]⟩,
  ⟨[(1, 8), (6, 9)], 2, [17, 20], [[20, 21, 24], [17, 18, 21]]⟩,
  ⟨[(0, 2), (1, 3), (2, 4), (3, 4), (4, 7), (6, 8), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[546476617, 9605705, 299593, 8777, 1097, 4, 33, 265],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [17], [], [], [14], [], [], [], [12], [], [], [10], [], [6], [], [], [5, 6], [], [1], [], [], [0, 1], [], [2], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24], [], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 24], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 24], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 24], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 24], [0, 1, 4], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24], [5, 6, 7], [5, 6, 7, 8, 9, 10], [8, 10], [12, 13], [16, 17], [14, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0315


open D0315
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0315
namespace Bench.D1580
namespace D1580
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 17), (2, 18), (3, 4), (3, 15), (3, 17), (4, 5), (4, 15), (5, 6), (5, 15), (5, 16), (6, 7), (6, 11), (6, 14), (6, 16), (7, 8), (7, 11), (7, 12), (8, 9), (8, 12), (9, 10), (9, 12), (9, 13), (10, 13), (10, 14), (10, 19), (11, 12), (11, 13), (11, 14), (12, 13), (13, 14), (14, 16), (14, 17), (14, 18), (14, 19), (15, 16), (15, 17), (16, 17), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 45], [[4, 5, 45]]⟩,
  ⟨[(0, 2)], 2, [30, 39], [[39, 40, 45], [30, 31, 40]]⟩,
  ⟨[(2, 3)], 1, [29, 36], [[29, 30, 36]]⟩,
  ⟨[(2, 4)], 1, [38, 44], [[38, 39, 44]]⟩,
  ⟨[(4, 5)], 1, [37, 43], [[37, 38, 43]]⟩,
  ⟨[(5, 6)], 1, [19, 20], [[19, 20, 37]]⟩,
  ⟨[(2, 7)], 2, [18, 33], [[33, 34, 36], [18, 19, 34]]⟩,
  ⟨[(0, 6), (4, 7)], 2, [3, 7], [[7, 8, 44], [3, 4, 8]]⟩,
  ⟨[(4, 7)], 1, [32, 35], [[32, 33, 35]]⟩,
  ⟨[(0, 8)], 2, [17, 23], [[22, 23, 32], [17, 18, 22]]⟩,
  ⟨[(5, 8)], 1, [41, 42], [[41, 42, 43]]⟩,
  ⟨[(4, 8)], 2, [6, 10], [[6, 7, 11], [10, 11, 42]]⟩,
  ⟨[], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[(4, 9)], 2, [12, 16], [[15, 16, 41], [12, 13, 15]]⟩,
  ⟨[(2, 9)], 2, [14], [[14, 16, 20]]⟩,
  ⟨[(0, 8), (3, 9)], 2, [26, 27], [[26, 28, 29], [27, 28, 35]]⟩,
  ⟨[(5, 8)], 2, [21, 24], [[21, 23, 25], [24, 25, 27]]⟩,
  ⟨[(0, 1), (1, 6), (2, 6), (3, 4), (4, 6), (5, 6), (6, 7), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[283209, 8540745, 287461961, 545353, 1097, 70217, 137, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [25], [], [], [15], [], [], [8], [], [7], [], [6, 7], [], [], [], [], [4], [], [12], [], [], [0], [], [0, 1], [], [2], [0, 1, 2, 3, 11, 12, 13, 16, 17, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [11, 12], [0, 1, 3, 11, 12, 13], [17], [0, 1, 3], [0, 1, 3, 11, 12, 13, 16, 17], [4, 18], [4, 5, 6, 7, 8, 9, 10, 18, 19], [4, 5, 6, 7, 8, 9, 10, 14, 15, 18, 19, 20], [4, 5, 6, 7, 8, 9, 10, 14, 15, 18, 19, 20, 22, 24, 25], [5, 6, 7], [8, 9], [5, 6, 7, 8, 9, 10], [14, 15], [24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1580


open D1580
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1580
namespace Bench.D1783
namespace D1783
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 13), (1, 18), (2, 3), (2, 13), (2, 15), (3, 4), (3, 15), (4, 5), (4, 14), (4, 15), (5, 6), (5, 14), (5, 16), (6, 7), (6, 12), (6, 16), (7, 8), (7, 12), (8, 9), (8, 11), (8, 12), (9, 10), (9, 11), (10, 11), (10, 18), (11, 12), (11, 13), (11, 15), (11, 17), (11, 18), (12, 16), (12, 17), (13, 15), (13, 18), (14, 15), (14, 16), (14, 17), (15, 17), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [39, 40, 42], [[39, 40, 42]]⟩,
  ⟨[(0, 2)], 1, [15, 16], [[15, 16, 39]]⟩,
  ⟨[(1, 3)], 1, [38, 41], [[38, 40, 41]]⟩,
  ⟨[(2, 4)], 2, [11, 13], [[11, 12, 15], [12, 13, 38]]⟩,
  ⟨[(0, 4)], 1, [34, 35], [[34, 35, 42]]⟩,
  ⟨[(1, 5)], 2, [14, 18], [[18, 19, 34], [14, 16, 19]]⟩,
  ⟨[(1, 4), (2, 5)], 2, [29, 31], [[29, 32, 35], [31, 32, 41]]⟩,
  ⟨[(0, 5)], 1, [9, 10], [[9, 10, 13]]⟩,
  ⟨[(0, 6)], 1, [30, 36], [[30, 31, 36]]⟩,
  ⟨[(0, 6)], 2, [6, 7], [[7, 8, 36], [6, 8, 10]]⟩,
  ⟨[], 1, [3, 4], [[3, 4, 7]]⟩,
  ⟨[(0, 7)], 2, [5, 33], [[4, 5, 37], [30, 33, 37]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 33]]⟩,
  ⟨[], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(7, 8)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(4, 8)], 1, [23, 24], [[23, 24, 29]]⟩,
  ⟨[(2, 8)], 2, [17, 20], [[20, 21, 24], [17, 18, 21]]⟩,
  ⟨[(2, 8), (7, 9)], 2, [22, 25], [[22, 23, 26], [25, 26, 27]]⟩,
  ⟨[(0, 4), (1, 4), (2, 6), (3, 5), (4, 5)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9587273, 281161, 17, 4681, 265, 68169, 4304554569, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [5], [], [10], [], [], [12], [], [], [12, 14], [], [20], [], [], [], [18], [], [3], [], [], [2, 3], [], [0], [0, 1], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [2, 3, 4], [2, 3, 4, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [2, 3, 4, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [17, 18], [2, 3, 4, 15], [10, 11], [5, 8], [12, 14, 21], [20, 23], [2, 3, 4, 15, 17, 18, 19, 20, 23, 24], [2, 3, 4, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24], [2, 3, 4, 15, 17, 18, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1783


open D1783
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1783
namespace Bench.D2626
namespace D2626
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 15), (2, 16), (3, 4), (3, 13), (3, 15), (4, 5), (4, 13), (5, 6), (5, 11), (5, 12), (5, 13), (6, 7), (6, 11), (7, 8), (7, 11), (7, 14), (8, 9), (8, 14), (8, 17), (9, 10), (9, 17), (10, 12), (10, 17), (10, 18), (11, 12), (11, 14), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 15), (14, 17), (15, 16), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [6, 7, 11], [[6, 7, 11]]⟩,
  ⟨[], 1, [10, 39], [[10, 11, 39]]⟩,
  ⟨[(1, 3)], 1, [8, 41], [[7, 8, 41]]⟩,
  ⟨[(1, 3)], 2, [33, 36], [[33, 35, 39], [35, 36, 41]]⟩,
  ⟨[(1, 4)], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[(1, 4)], 2, [5, 38], [[4, 5, 42], [36, 38, 42]]⟩,
  ⟨[], 1, [28, 30], [[28, 30, 38]]⟩,
  ⟨[], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(4, 5)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(4, 5)], 1, [29, 37], [[28, 29, 37]]⟩,
  ⟨[], 1, [34, 40], [[34, 37, 40]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 40]]⟩,
  ⟨[(5, 7)], 2, [23, 26], [[23, 25, 27], [26, 27, 29]]⟩,
  ⟨[(6, 8)], 1, [31, 32], [[31, 32, 34]]⟩,
  ⟨[(3, 9)], 2, [15, 17], [[16, 17, 33], [15, 16, 31]]⟩,
  ⟨[(3, 8), (5, 9)], 2, [20, 21], [[20, 22, 24], [21, 22, 32]]⟩,
  ⟨[(2, 8), (5, 9)], 2, [9, 12], [[12, 13, 17], [9, 10, 13]]⟩,
  ⟨[(3, 8), (5, 9)], 2, [14, 18], [[14, 15, 19], [18, 19, 21]]⟩,
  ⟨[(0, 4), (2, 4), (4, 5), (5, 8), (6, 9), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37449, 70217, 1097, 4477513, 137, 17, 34886217, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [14], [], [], [19], [], [], [24], [], [3], [], [], [], [2, 3], [], [0], [], [0, 1], [], [], [4], [], [], [9], [0, 1, 4, 5, 7, 8, 9, 10, 11, 12, 13], [9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], [7], [0, 1, 5], [2, 3, 6], [0, 1, 5, 7, 8], [2, 3, 6, 20, 23, 24], [2, 3, 6, 19, 20, 21, 22, 23, 24], [0, 1, 4, 5, 7, 8, 11, 12], [2, 3, 6, 14, 17, 18, 19, 20, 21, 22, 23, 24], [23, 24], [4, 11], [19, 22], [14, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2626


open D2626
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2626
namespace Bench.D5069
namespace D5069
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 11), (0, 17), (1, 2), (1, 11), (1, 12), (2, 3), (2, 12), (3, 4), (3, 12), (3, 13), (4, 5), (4, 13), (4, 14), (5, 6), (5, 14), (6, 7), (6, 14), (6, 15), (7, 8), (7, 15), (8, 9), (8, 15), (8, 16), (8, 18), (9, 10), (9, 18), (10, 17), (10, 18), (11, 12), (11, 13), (11, 14), (11, 15), (11, 16), (11, 17), (12, 13), (13, 14), (14, 15), (15, 16), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [40, 41, 42], [[40, 41, 42]]⟩,
  ⟨[(1, 2)], 1, [24, 25], [[24, 25, 41]]⟩,
  ⟨[], 1, [22, 27], [[22, 25, 27]]⟩,
  ⟨[(1, 3)], 2, [26, 28], [[26, 27, 29], [28, 29, 42]]⟩,
  ⟨[], 1, [3], [[1, 3, 28]]⟩,
  ⟨[(0, 3)], 2, [2, 34], [[34, 35, 40], [2, 3, 35]]⟩,
  ⟨[(2, 3)], 2, [23, 33], [[33, 34, 39], [23, 24, 39]]⟩,
  ⟨[], 1, [32, 38], [[32, 33, 38]]⟩,
  ⟨[(4, 5)], 1, [31, 37], [[31, 32, 37]]⟩,
  ⟨[(5, 6)], 1, [30, 36], [[30, 31, 36]]⟩,
  ⟨[], 1, [10, 11], [[10, 11, 36]]⟩,
  ⟨[(5, 7)], 2, [9, 14], [[9, 11, 13], [13, 14, 37]]⟩,
  ⟨[(2, 7), (6, 8)], 2, [0, 6], [[0, 2, 5], [5, 6, 30]]⟩,
  ⟨[(5, 7)], 2, [4, 7], [[4, 6, 8], [7, 8, 10]]⟩,
  ⟨[(4, 8)], 1, [18, 19], [[18, 19, 38]]⟩,
  ⟨[(6, 9)], 2, [12, 15], [[12, 14, 16], [15, 16, 18]]⟩,
  ⟨[(3, 8), (6, 9)], 2, [17, 20], [[20, 21, 23], [17, 19, 21]]⟩,
  ⟨[(0, 5), (1, 7), (2, 4), (3, 4), (5, 6), (6, 8), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 65, 2193, 17041, 561809, 17994385, 8, 34771601],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [7], [], [], [5], [], [5, 6], [], [], [9], [], [], [2], [], [2, 3], [], [], [1], [], [0, 1], [], [], [], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], [20, 22], [7, 8], [5, 6, 7, 8, 11, 12], [5, 6, 7, 8, 9, 10, 11, 12, 13], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [18], [5, 6, 11], [9, 10], [2, 3, 4], [0, 1, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5069


open D5069
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5069
noncomputable def D0142seed1_0 := weave 16 Bench.D0142.init Bench.D0291.init
noncomputable def D0142seed1_1 := weave 16 Bench.D0293.init Bench.D0315.init
noncomputable def D0142seed1_2 := weave 16 Bench.D1580.init Bench.D1783.init
noncomputable def D0142seed1_3 := weave 16 Bench.D2626.init Bench.D5069.init
noncomputable def D0142seed2_0 := weave 17 D0142seed1_0 D0142seed1_1
noncomputable def D0142seed2_1 := weave 17 D0142seed1_2 D0142seed1_3
noncomputable def D0142seed3_0 := weave 18 D0142seed2_0 D0142seed2_1
theorem D0142v0 : Verified Wide11x3.dims Wide11x3.wires D0142seed3_0 0 D0142seed3_0 := start _ _ _
theorem D0142ck9 : checkChunk Wide11x3.dims Wide11x3.wires (validMask Wide11x3.dims) 9 D0142seed3_0 = true := by decide +kernel
theorem D0142v9 : Verified Wide11x3.dims Wide11x3.wires D0142seed3_0 9 (validMask Wide11x3.dims) := chunk_verified (n:=9) Wide11x3.good Wide11x3.perm D0142v0 D0142ck9
theorem D0142split3_0 : Full Wide11x2.dims Wide11x2.wires D0142seed2_0 9 ∧ Full Wide11x2.dims Wide11x2.wires D0142seed2_1 9 :=
  split_batch (n:=18) Wide11x2.good Wide11x3.good Wide11x3.mapped rfl D0142v9
theorem D0142split2_0 : Full Wide11x1.dims Wide11x1.wires D0142seed1_0 9 ∧ Full Wide11x1.dims Wide11x1.wires D0142seed1_1 9 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0142split3_0.1
theorem D0142split2_1 : Full Wide11x1.dims Wide11x1.wires D0142seed1_2 9 ∧ Full Wide11x1.dims Wide11x1.wires D0142seed1_3 9 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0142split3_0.2
theorem D0142split1_0 : Full gs net Bench.D0142.init 9 ∧ Full gs net Bench.D0291.init 9 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0142split2_0.1
theorem D0142split1_1 : Full gs net Bench.D0293.init 9 ∧ Full gs net Bench.D0315.init 9 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0142split2_0.2
theorem D0142split1_2 : Full gs net Bench.D1580.init 9 ∧ Full gs net Bench.D1783.init 9 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0142split2_1.1
theorem D0142split1_3 : Full gs net Bench.D2626.init 9 ∧ Full gs net Bench.D5069.init 9 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0142split2_1.2
theorem Bench.D0142.result : Certified Bench.D0142.D0142.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0142.program_ok routing D0142split1_0.1
#print axioms Bench.D0142.result
theorem Bench.D0291.result : Certified Bench.D0291.D0291.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0291.program_ok routing D0142split1_0.2
#print axioms Bench.D0291.result
theorem Bench.D0293.result : Certified Bench.D0293.D0293.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0293.program_ok routing D0142split1_1.1
#print axioms Bench.D0293.result
theorem Bench.D0315.result : Certified Bench.D0315.D0315.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0315.program_ok routing D0142split1_1.2
#print axioms Bench.D0315.result
theorem Bench.D1580.result : Certified Bench.D1580.D1580.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1580.program_ok routing D0142split1_2.1
#print axioms Bench.D1580.result
theorem Bench.D1783.result : Certified Bench.D1783.D1783.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1783.program_ok routing D0142split1_2.2
#print axioms Bench.D1783.result
theorem Bench.D2626.result : Certified Bench.D2626.D2626.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2626.program_ok routing D0142split1_3.1
#print axioms Bench.D2626.result
theorem Bench.D5069.result : Certified Bench.D5069.D5069.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5069.program_ok routing D0142split1_3.2
#print axioms Bench.D5069.result
