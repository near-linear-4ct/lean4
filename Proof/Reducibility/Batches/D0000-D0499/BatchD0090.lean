import Wide11x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D0090
namespace D0090
noncomputable def patch : Patch := ⟨11, 7, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 16), (1, 17), (2, 3), (2, 14), (2, 16), (3, 4), (3, 14), (4, 5), (4, 14), (4, 15), (5, 6), (5, 15), (6, 7), (6, 11), (6, 13), (6, 15), (7, 8), (7, 11), (8, 9), (8, 11), (8, 12), (9, 10), (9, 12), (10, 12), (10, 17), (11, 12), (11, 13), (11, 16), (12, 16), (12, 17), (13, 14), (13, 15), (13, 16), (14, 15), (14, 16), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [32, 33, 39], [[32, 33, 39]]⟩,
  ⟨[(1, 2)], 1, [27, 28], [[27, 28, 33]]⟩,
  ⟨[(0, 3)], 1, [29, 31], [[29, 31, 32]]⟩,
  ⟨[(3, 4)], 1, [23, 24], [[23, 24, 29]]⟩,
  ⟨[(2, 4)], 2, [22, 25], [[25, 26, 27], [22, 24, 26]]⟩,
  ⟨[(0, 5)], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(1, 4)], 2, [0, 4], [[4, 5, 39], [0, 2, 5]]⟩,
  ⟨[(3, 5)], 1, [30, 36], [[30, 31, 36]]⟩,
  ⟨[], 1, [34, 38], [[34, 36, 38]]⟩,
  ⟨[(3, 6)], 2, [3, 7], [[3, 4, 8], [7, 8, 38]]⟩,
  ⟨[(3, 7)], 1, [35, 37], [[34, 35, 37]]⟩,
  ⟨[(5, 8)], 2, [17, 19], [[18, 19, 35], [17, 18, 30]]⟩,
  ⟨[(2, 8)], 2, [16, 20], [[16, 17, 21], [20, 21, 23]]⟩,
  ⟨[(5, 8)], 1, [12, 13], [[12, 13, 37]]⟩,
  ⟨[(2, 8)], 2, [11, 14], [[14, 15, 19], [11, 13, 15]]⟩,
  ⟨[(2, 8), (3, 9)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(0, 4), (1, 6), (2, 8), (3, 9), (4, 8), (5, 9), (6, 7), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[150089, 17910345, 281161, 137, 8777, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [], [], [], [15], [], [], [10], [], [1], [], [0, 1], [], [], [3], [], [], [], [2, 3], [], [5], [], [5, 6], [], [], [18], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22], [5, 6, 19], [8], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 22], [0, 1, 2, 3, 4, 7, 9], [2, 3, 7], [0, 1, 2, 3, 4, 7, 9, 10, 11, 12], [0, 1, 4], [10, 11], [14, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0090


open D0090
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0090
namespace Bench.D0091
namespace D0091
noncomputable def patch : Patch := ⟨11, 7, [(0, 1), (0, 10), (0, 15), (1, 2), (1, 15), (1, 17), (2, 3), (2, 16), (2, 17), (3, 4), (3, 11), (3, 16), (4, 5), (4, 11), (5, 6), (5, 11), (5, 12), (6, 7), (6, 12), (7, 8), (7, 12), (7, 14), (8, 9), (8, 13), (8, 14), (9, 10), (9, 13), (10, 13), (10, 15), (11, 12), (11, 14), (11, 16), (12, 14), (13, 14), (13, 15), (13, 16), (13, 17), (14, 16), (15, 17), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 28], [[1, 2, 28]]⟩,
  ⟨[(0, 1)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[], 1, [5, 38], [[4, 5, 38]]⟩,
  ⟨[(0, 2)], 2, [27, 36], [[27, 28, 34], [34, 36, 38]]⟩,
  ⟨[(0, 3)], 1, [3, 8], [[3, 5, 8]]⟩,
  ⟨[(0, 3)], 2, [7, 35], [[7, 8, 39], [35, 36, 39]]⟩,
  ⟨[(2, 4)], 1, [25, 26], [[25, 26, 27]]⟩,
  ⟨[(2, 5)], 1, [33, 37], [[33, 35, 37]]⟩,
  ⟨[(2, 6)], 2, [22, 24], [[23, 24, 33], [22, 23, 26]]⟩,
  ⟨[(2, 6)], 1, [30, 31], [[30, 31, 37]]⟩,
  ⟨[(3, 6)], 2, [6, 10], [[10, 11, 31], [6, 7, 11]]⟩,
  ⟨[(2, 7)], 1, [19, 21], [[19, 21, 24]]⟩,
  ⟨[(3, 7)], 2, [20, 29], [[29, 30, 32], [20, 21, 32]]⟩,
  ⟨[(7, 8)], 1, [17, 18], [[17, 18, 20]]⟩,
  ⟨[(7, 8)], 2, [14, 15], [[15, 16, 29], [14, 16, 18]]⟩,
  ⟨[(2, 8)], 2, [9, 12], [[9, 10, 13], [12, 13, 15]]⟩,
  ⟨[(0, 1), (2, 6), (3, 8), (4, 9), (5, 6), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1097, 70217, 9065033, 2249289, 4, 137, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [], [], [21], [], [], [], [17], [], [], [9], [], [0], [], [0, 1], [], [], [3], [], [3, 4], [], [], [], [7], [], [12], [12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [0, 1, 2], [0, 1, 2, 3, 4, 5, 6], [8, 9], [3, 4, 6], [7, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10], [20, 21], [15, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0091


open D0091
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0091
namespace Bench.D0092
namespace D0092
noncomputable def patch : Patch := ⟨11, 7, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 15), (1, 17), (2, 3), (2, 15), (3, 4), (3, 12), (3, 15), (4, 5), (4, 12), (5, 6), (5, 12), (5, 13), (6, 7), (6, 13), (7, 8), (7, 13), (7, 14), (8, 9), (8, 11), (8, 14), (8, 16), (9, 10), (9, 16), (10, 16), (10, 17), (11, 12), (11, 14), (11, 15), (11, 16), (11, 17), (12, 13), (12, 14), (12, 15), (13, 14), (15, 17), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [32, 33, 39], [[32, 33, 39]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 39]]⟩,
  ⟨[(0, 3)], 1, [22, 24], [[22, 24, 32]]⟩,
  ⟨[(2, 3)], 2, [21, 25], [[21, 24, 26], [25, 26, 27]]⟩,
  ⟨[(0, 4)], 1, [2], [[1, 2, 28]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(1, 4)], 2, [4, 31], [[31, 33, 38], [4, 5, 38]]⟩,
  ⟨[(2, 5)], 1, [23, 30], [[22, 23, 30]]⟩,
  ⟨[(2, 5)], 2, [35, 36], [[29, 31, 36], [29, 30, 35]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 36]]⟩,
  ⟨[(4, 6)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(2, 7)], 1, [18, 20], [[18, 20, 23]]⟩,
  ⟨[(5, 7)], 2, [19, 34], [[34, 35, 37], [19, 20, 37]]⟩,
  ⟨[(4, 8)], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(4, 8)], 2, [11, 15], [[11, 12, 14], [14, 15, 34]]⟩,
  ⟨[(7, 8)], 2, [13, 16], [[13, 15, 17], [16, 17, 19]]⟩,
  ⟨[(0, 1), (1, 6), (3, 4), (4, 7), (5, 8), (6, 9), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4532553, 585, 35145, 1124681, 17, 17115465, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [], [], [], [16], [], [9], [], [], [8, 9], [], [4], [], [2, 4], [], [], [0], [], [0, 1], [], [], [], [7], [], [], [18], [18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13], [7, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6], [8, 9, 10], [0, 1, 6], [15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0092


open D0092
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0092
namespace Bench.D0095
namespace D0095
noncomputable def patch : Patch := ⟨11, 7, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 15), (1, 17), (2, 3), (2, 15), (3, 4), (3, 12), (3, 15), (4, 5), (4, 11), (4, 12), (5, 6), (5, 11), (6, 7), (6, 11), (6, 13), (7, 8), (7, 13), (8, 9), (8, 13), (8, 14), (8, 16), (9, 10), (9, 16), (10, 16), (10, 17), (11, 12), (11, 13), (11, 14), (12, 14), (12, 15), (12, 17), (13, 14), (14, 16), (14, 17), (15, 17), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [30, 31, 35], [[30, 31, 35]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 35]]⟩,
  ⟨[(1, 3)], 1, [29, 32], [[29, 31, 32]]⟩,
  ⟨[], 1, [34, 37], [[32, 34, 37]]⟩,
  ⟨[(1, 4)], 2, [24, 39], [[36, 37, 39], [23, 24, 36]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 39]]⟩,
  ⟨[(4, 6)], 2, [21, 25], [[25, 26, 27], [21, 24, 26]]⟩,
  ⟨[(1, 6)], 1, [33, 38], [[33, 34, 38]]⟩,
  ⟨[(6, 7)], 1, [9, 10], [[9, 10, 33]]⟩,
  ⟨[(3, 8)], 2, [8, 12], [[12, 13, 29], [8, 9, 13]]⟩,
  ⟨[(4, 8)], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(6, 7)], 2, [0, 4], [[4, 5, 38], [0, 2, 5]]⟩,
  ⟨[(3, 7)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(0, 8)], 1, [17, 18], [[17, 18, 30]]⟩,
  ⟨[(4, 9)], 2, [11, 14], [[14, 15, 17], [11, 12, 15]]⟩,
  ⟨[(2, 8), (4, 9)], 2, [16, 19], [[19, 20, 22], [16, 18, 20]]⟩,
  ⟨[(0, 3), (1, 7), (2, 3), (3, 6), (4, 6), (5, 6), (6, 8), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4425, 585, 280905, 8997193, 17, 17385801, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [], [], [], [8], [], [6], [], [], [5, 6], [], [], [11], [], [3], [], [2, 3], [], [], [1], [], [0, 1], [], [], [], [15], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [10, 11], [2, 3, 4], [0, 1, 2, 3, 4, 21, 22], [0, 1, 2, 3, 4, 10, 11, 20, 21, 22], [5, 6, 12], [5, 6, 7, 8, 12, 13], [0, 1, 21], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 19, 20, 21, 22], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0095


open D0095
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0095
namespace Bench.D0278
namespace D0278
noncomputable def patch : Patch := ⟨11, 7, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 13), (1, 17), (2, 3), (2, 13), (2, 16), (3, 4), (3, 16), (4, 5), (4, 12), (4, 16), (5, 6), (5, 12), (5, 15), (6, 7), (6, 15), (7, 8), (7, 11), (7, 15), (8, 9), (8, 11), (9, 10), (9, 11), (9, 14), (10, 14), (10, 17), (11, 14), (11, 15), (12, 13), (12, 15), (12, 16), (13, 14), (13, 15), (13, 16), (13, 17), (14, 15), (14, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [31, 33, 36], [[31, 33, 36]]⟩,
  ⟨[(1, 2)], 1, [12, 13], [[12, 13, 33]]⟩,
  ⟨[(2, 3)], 1, [11, 15], [[11, 12, 15]]⟩,
  ⟨[(0, 3)], 2, [16, 35], [[15, 16, 32], [31, 32, 35]]⟩,
  ⟨[(2, 4)], 1, [9, 10], [[9, 10, 13]]⟩,
  ⟨[(1, 4)], 2, [6, 7], [[6, 8, 10], [7, 8, 36]]⟩,
  ⟨[(2, 5)], 1, [34, 38], [[34, 35, 38]]⟩,
  ⟨[(5, 6)], 1, [37, 39], [[34, 37, 39]]⟩,
  ⟨[(2, 7)], 2, [3, 5], [[4, 5, 37], [3, 4, 7]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [28], [[1, 2, 28]]⟩,
  ⟨[(2, 7)], 2, [27], [[27, 28, 39]]⟩,
  ⟨[(5, 7)], 1, [29, 30], [[29, 30, 38]]⟩,
  ⟨[(5, 8)], 2, [24, 25], [[24, 26, 27], [25, 26, 29]]⟩,
  ⟨[(5, 8)], 1, [20, 21], [[20, 21, 30]]⟩,
  ⟨[(3, 8)], 2, [14, 17], [[17, 18, 21], [14, 16, 18]]⟩,
  ⟨[(3, 8), (5, 9)], 2, [19, 22], [[19, 20, 23], [22, 23, 25]]⟩,
  ⟨[(0, 2), (1, 6), (2, 4), (3, 6), (5, 6), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1198665, 4681, 17, 71977545, 68169, 265, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [], [], [], [10], [], [12], [], [], [15], [], [], [15, 17], [], [20], [], [], [3], [], [], [2, 3], [], [0], [], [0, 1], [], [5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 6], [2, 3, 4], [12, 15, 16, 17, 21, 22], [18, 20], [15, 17, 21], [0, 1, 2, 3, 4, 6, 7, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22], [12, 15, 16, 17, 18, 19, 20, 21, 22], [12, 16], [10, 11], [0, 1, 2, 3, 4, 6, 7], [0, 1, 2, 3, 4, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0278


open D0278
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0278
namespace Bench.D0284
namespace D0284
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 12), (1, 2), (1, 12), (1, 14), (2, 3), (2, 14), (2, 15), (3, 4), (3, 15), (4, 5), (4, 11), (4, 15), (5, 6), (5, 11), (5, 16), (6, 7), (6, 16), (6, 17), (7, 8), (7, 17), (8, 9), (8, 13), (8, 17), (8, 18), (9, 10), (9, 13), (10, 12), (10, 13), (11, 14), (11, 15), (11, 16), (12, 13), (12, 14), (12, 16), (12, 18), (13, 18), (14, 15), (14, 16), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 36, 41], [[35, 36, 41]]⟩,
  ⟨[(1, 2)], 1, [33, 37], [[33, 36, 37]]⟩,
  ⟨[], 1, [23, 25], [[23, 25, 37]]⟩,
  ⟨[(1, 3)], 2, [24, 40], [[40, 41, 42], [24, 25, 42]]⟩,
  ⟨[(2, 4)], 1, [28, 29], [[28, 29, 33]]⟩,
  ⟨[(4, 5)], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(0, 5)], 1, [34, 39], [[34, 35, 39]]⟩,
  ⟨[(0, 6)], 2, [0, 5], [[0, 2, 4], [4, 5, 34]]⟩,
  ⟨[(3, 6)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[(2, 6)], 2, [17, 18], [[18, 19, 40], [17, 19, 21]]⟩,
  ⟨[(0, 7)], 1, [30, 32], [[30, 32, 39]]⟩,
  ⟨[(0, 7)], 2, [14, 15], [[14, 16, 18], [15, 16, 32]]⟩,
  ⟨[(1, 7), (4, 8)], 2, [22, 26], [[26, 27, 29], [22, 23, 27]]⟩,
  ⟨[(4, 8)], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(0, 8)], 2, [13, 38], [[12, 13, 31], [30, 31, 38]]⟩,
  ⟨[(3, 8)], 2, [3, 8], [[7, 8, 38], [3, 5, 7]]⟩,
  ⟨[(3, 8)], 2, [6, 9], [[9, 10, 13], [6, 8, 10]]⟩,
  ⟨[(0, 5), (1, 3), (2, 8), (3, 9), (4, 5), (5, 9), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 4, 9587273, 33, 265, 68169, 543305, 34753097],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [15], [], [], [3], [], [], [1], [], [], [0, 1], [], [6], [], [], [9], [], [], [13], [], [], [13, 14], [], [], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24], [7, 8], [0, 1, 2, 3, 4, 5], [0, 1, 4], [6, 10], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24], [15, 16], [0, 1, 2, 3, 4, 5, 6, 10, 11, 15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 24], [22], [2, 3], [0, 1, 2, 3, 4, 5, 6, 10, 11], [9, 12], [9, 12, 13, 14, 20, 21], [13, 14, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0284


open D0284
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0284
namespace Bench.D0289
namespace D0289
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 16), (3, 4), (3, 16), (3, 17), (4, 5), (4, 17), (5, 6), (5, 14), (5, 17), (6, 7), (6, 12), (6, 14), (7, 8), (7, 11), (7, 12), (8, 9), (8, 11), (9, 10), (9, 11), (9, 13), (9, 15), (10, 15), (10, 18), (11, 12), (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (14, 17), (15, 16), (15, 18), (16, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 35, 36], [[34, 35, 36]]⟩,
  ⟨[(0, 2)], 1, [32, 33], [[32, 33, 34]]⟩,
  ⟨[(1, 3)], 1, [26, 27], [[26, 27, 35]]⟩,
  ⟨[(2, 4)], 2, [25, 30], [[25, 26, 31], [30, 31, 32]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 30]]⟩,
  ⟨[(3, 5)], 2, [19, 22], [[19, 20, 23], [22, 23, 25]]⟩,
  ⟨[(1, 4), (3, 5)], 2, [16, 18], [[16, 17, 21], [17, 18, 33]]⟩,
  ⟨[(0, 5)], 1, [37, 39], [[36, 37, 39]]⟩,
  ⟨[], 1, [40, 42], [[39, 40, 42]]⟩,
  ⟨[(2, 7)], 2, [24, 29], [[28, 29, 40], [24, 27, 28]]⟩,
  ⟨[], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(2, 6)], 2, [0, 4], [[0, 2, 5], [4, 5, 42]]⟩,
  ⟨[(0, 7)], 1, [13, 14], [[13, 14, 18]]⟩,
  ⟨[(5, 7)], 2, [15, 41], [[14, 15, 38], [37, 38, 41]]⟩,
  ⟨[(7, 8)], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(7, 8)], 2, [8, 9], [[8, 10, 12], [9, 10, 41]]⟩,
  ⟨[(0, 8)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(0, 6), (1, 8), (2, 9), (3, 6), (4, 7), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1124681, 141641, 71903561, 18761, 139012425, 17, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [8], [], [1], [], [0, 1], [], [], [2], [], [], [2, 4], [], [], [7], [], [], [15], [], [17], [], [17, 18], [], [], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [15, 19], [17, 18, 20], [15, 17, 18, 19, 20, 21], [7, 16], [7, 15, 16, 17, 18, 19, 20, 21, 23], [22], [7, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6], [2, 4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 3], [8, 9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0289


open D0289
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0289
namespace Bench.D1576
namespace D1576
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 16), (2, 17), (3, 4), (3, 14), (3, 16), (4, 5), (4, 14), (5, 6), (5, 12), (5, 14), (5, 15), (6, 7), (6, 12), (7, 8), (7, 12), (7, 13), (8, 9), (8, 13), (9, 10), (9, 11), (9, 13), (10, 11), (10, 15), (10, 18), (11, 12), (11, 13), (11, 15), (12, 13), (12, 15), (14, 15), (14, 16), (15, 16), (15, 17), (15, 18), (16, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 39, 41], [[38, 39, 41]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 41]]⟩,
  ⟨[(2, 3)], 1, [6, 11], [[6, 7, 11]]⟩,
  ⟨[(0, 3)], 2, [10, 36], [[36, 37, 38], [10, 11, 37]]⟩,
  ⟨[(1, 4)], 1, [40, 42], [[39, 40, 42]]⟩,
  ⟨[(4, 5)], 1, [29, 30], [[29, 30, 40]]⟩,
  ⟨[], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(4, 5)], 2, [0, 4], [[0, 2, 5], [4, 5, 42]]⟩,
  ⟨[(2, 5)], 2, [3], [[3, 4, 8]]⟩,
  ⟨[(4, 5)], 1, [28, 33], [[28, 29, 33]]⟩,
  ⟨[], 1, [31, 35], [[31, 33, 35]]⟩,
  ⟨[(1, 6)], 2, [15, 16], [[15, 17, 35], [16, 17, 36]]⟩,
  ⟨[(5, 7)], 1, [25, 26], [[25, 26, 28]]⟩,
  ⟨[(1, 7)], 2, [27, 34], [[26, 27, 32], [31, 32, 34]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 34]]⟩,
  ⟨[(6, 9)], 2, [14, 18], [[18, 19, 21], [14, 15, 19]]⟩,
  ⟨[(3, 8), (5, 9)], 2, [9, 12], [[9, 10, 13], [12, 13, 16]]⟩,
  ⟨[(6, 8), (7, 9)], 2, [20, 23], [[23, 24, 27], [20, 22, 24]]⟩,
  ⟨[(0, 2), (1, 4), (3, 6), (4, 7), (5, 6), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[76829257, 37449, 4477513, 1097, 135753, 137, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [15], [], [], [14], [], [], [22], [], [2], [], [], [2, 3], [], [], [5], [], [4, 5], [], [], [1], [], [], [0, 1], [9], [0, 1, 4, 5, 6, 7, 8, 9, 10, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], [0, 1, 4, 5, 6, 7, 8], [0, 1, 7], [0, 1, 4, 5, 6, 7, 8, 10, 12], [4, 5, 6], [10], [2, 3, 11], [21, 22], [2, 3, 11, 20, 21, 22], [2, 3, 11, 14, 20, 21, 22, 23, 24], [2, 3, 11, 14, 15, 16, 19, 20, 21, 22, 23, 24], [14, 23], [15, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1576


open D1576
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1576
noncomputable def D0090seed1_0 := weave 16 Bench.D0090.init Bench.D0091.init
noncomputable def D0090seed1_1 := weave 16 Bench.D0092.init Bench.D0095.init
noncomputable def D0090seed1_2 := weave 16 Bench.D0278.init Bench.D0284.init
noncomputable def D0090seed1_3 := weave 16 Bench.D0289.init Bench.D1576.init
noncomputable def D0090seed2_0 := weave 17 D0090seed1_0 D0090seed1_1
noncomputable def D0090seed2_1 := weave 17 D0090seed1_2 D0090seed1_3
noncomputable def D0090seed3_0 := weave 18 D0090seed2_0 D0090seed2_1
theorem D0090v0 : Verified Wide11x3.dims Wide11x3.wires D0090seed3_0 0 D0090seed3_0 := start _ _ _
theorem D0090ck10 : checkChunk Wide11x3.dims Wide11x3.wires (validMask Wide11x3.dims) 10 D0090seed3_0 = true := by decide +kernel
theorem D0090v10 : Verified Wide11x3.dims Wide11x3.wires D0090seed3_0 10 (validMask Wide11x3.dims) := chunk_verified (n:=10) Wide11x3.good Wide11x3.perm D0090v0 D0090ck10
theorem D0090split3_0 : Full Wide11x2.dims Wide11x2.wires D0090seed2_0 10 ∧ Full Wide11x2.dims Wide11x2.wires D0090seed2_1 10 :=
  split_batch (n:=18) Wide11x2.good Wide11x3.good Wide11x3.mapped rfl D0090v10
theorem D0090split2_0 : Full Wide11x1.dims Wide11x1.wires D0090seed1_0 10 ∧ Full Wide11x1.dims Wide11x1.wires D0090seed1_1 10 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0090split3_0.1
theorem D0090split2_1 : Full Wide11x1.dims Wide11x1.wires D0090seed1_2 10 ∧ Full Wide11x1.dims Wide11x1.wires D0090seed1_3 10 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0090split3_0.2
theorem D0090split1_0 : Full gs net Bench.D0090.init 10 ∧ Full gs net Bench.D0091.init 10 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0090split2_0.1
theorem D0090split1_1 : Full gs net Bench.D0092.init 10 ∧ Full gs net Bench.D0095.init 10 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0090split2_0.2
theorem D0090split1_2 : Full gs net Bench.D0278.init 10 ∧ Full gs net Bench.D0284.init 10 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0090split2_1.1
theorem D0090split1_3 : Full gs net Bench.D0289.init 10 ∧ Full gs net Bench.D1576.init 10 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0090split2_1.2
theorem Bench.D0090.result : Certified Bench.D0090.D0090.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0090.program_ok routing D0090split1_0.1
#print axioms Bench.D0090.result
theorem Bench.D0091.result : Certified Bench.D0091.D0091.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0091.program_ok routing D0090split1_0.2
#print axioms Bench.D0091.result
theorem Bench.D0092.result : Certified Bench.D0092.D0092.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0092.program_ok routing D0090split1_1.1
#print axioms Bench.D0092.result
theorem Bench.D0095.result : Certified Bench.D0095.D0095.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0095.program_ok routing D0090split1_1.2
#print axioms Bench.D0095.result
theorem Bench.D0278.result : Certified Bench.D0278.D0278.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0278.program_ok routing D0090split1_2.1
#print axioms Bench.D0278.result
theorem Bench.D0284.result : Certified Bench.D0284.D0284.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0284.program_ok routing D0090split1_2.2
#print axioms Bench.D0284.result
theorem Bench.D0289.result : Certified Bench.D0289.D0289.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0289.program_ok routing D0090split1_3.1
#print axioms Bench.D0289.result
theorem Bench.D1576.result : Certified Bench.D1576.D1576.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1576.program_ok routing D0090split1_3.2
#print axioms Bench.D1576.result
