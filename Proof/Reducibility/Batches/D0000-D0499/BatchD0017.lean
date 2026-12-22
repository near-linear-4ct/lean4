import Wide11x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D0017
namespace D0017
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 12), (1, 2), (1, 11), (1, 12), (2, 3), (2, 11), (3, 4), (3, 11), (3, 13), (4, 5), (4, 13), (5, 6), (5, 13), (5, 14), (5, 17), (6, 7), (6, 16), (6, 17), (7, 8), (7, 16), (8, 9), (8, 16), (8, 18), (9, 10), (9, 14), (9, 15), (9, 18), (10, 12), (10, 15), (11, 12), (11, 13), (11, 15), (12, 15), (13, 14), (13, 15), (14, 15), (14, 17), (14, 18), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 36, 37], [[35, 36, 37]]⟩,
  ⟨[(0, 2)], 1, [14, 15], [[14, 15, 35]]⟩,
  ⟨[(0, 3)], 1, [26, 27], [[26, 27, 37]]⟩,
  ⟨[(3, 4)], 1, [28, 39], [[26, 28, 39]]⟩,
  ⟨[(0, 4)], 2, [16, 42], [[38, 39, 42], [15, 16, 38]]⟩,
  ⟨[(4, 5)], 1, [13, 19], [[13, 16, 19]]⟩,
  ⟨[(4, 5)], 2, [18, 41], [[18, 19, 40], [40, 41, 42]]⟩,
  ⟨[(5, 6)], 1, [17, 21], [[17, 18, 21]]⟩,
  ⟨[(5, 6)], 2, [20, 24], [[23, 24, 41], [20, 21, 23]]⟩,
  ⟨[(0, 6)], 2, [22], [[22, 24, 28]]⟩,
  ⟨[(3, 6)], 1, [25, 30], [[25, 27, 30]]⟩,
  ⟨[], 1, [29, 34], [[29, 30, 34]]⟩,
  ⟨[(1, 7)], 2, [31, 32], [[32, 33, 36], [31, 33, 34]]⟩,
  ⟨[(1, 8)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[], 2, [0, 4], [[0, 2, 5], [4, 5, 31]]⟩,
  ⟨[(1, 8)], 1, [9, 10], [[9, 10, 32]]⟩,
  ⟨[(2, 8)], 2, [8, 11], [[8, 10, 12], [11, 12, 14]]⟩,
  ⟨[(1, 8), (2, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 7), (1, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 4, 1097, 35145, 139602249, 272713, 67913, 17967433],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [5], [], [0], [], [0, 1], [], [], [2], [], [2, 3], [], [], [], [], [18], [], [15], [], [14, 15], [], [], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [12], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [11], [5, 6], [0, 1, 4], [0, 1, 2, 3, 4, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [2, 3, 23], [2, 3, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [20], [13, 14, 15, 16, 17, 18, 19, 20], [16, 18], [13, 14, 15], [13, 14, 15, 16, 17, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0017


open D0017
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0017
namespace Bench.D0075
namespace D0075
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 12), (1, 17), (1, 18), (2, 3), (2, 11), (2, 18), (3, 4), (3, 11), (4, 5), (4, 11), (4, 16), (5, 6), (5, 12), (5, 14), (5, 16), (6, 7), (6, 14), (7, 8), (7, 14), (7, 15), (8, 9), (8, 13), (8, 15), (9, 10), (9, 13), (10, 13), (10, 17), (11, 16), (11, 18), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 15), (13, 17), (14, 15), (15, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [38, 39, 41], [[38, 39, 41]]⟩,
  ⟨[], 1, [34, 36], [[34, 36, 41]]⟩,
  ⟨[(0, 3)], 1, [25, 26], [[25, 26, 38]]⟩,
  ⟨[], 1, [21, 23], [[21, 23, 26]]⟩,
  ⟨[(2, 4)], 2, [22, 33], [[33, 34, 40], [22, 23, 40]]⟩,
  ⟨[(1, 5)], 1, [29, 30], [[29, 30, 39]]⟩,
  ⟨[], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(0, 5)], 2, [0, 4], [[4, 5, 36], [0, 2, 5]]⟩,
  ⟨[(1, 6)], 1, [16, 17], [[16, 17, 33]]⟩,
  ⟨[(6, 7)], 1, [18, 35], [[16, 18, 35]]⟩,
  ⟨[(1, 7)], 2, [6, 42], [[35, 37, 42], [4, 6, 37]]⟩,
  ⟨[(0, 7), (3, 8)], 2, [24, 27], [[27, 28, 29], [24, 25, 28]]⟩,
  ⟨[(4, 7), (6, 8)], 2, [15, 19], [[19, 20, 22], [15, 17, 20]]⟩,
  ⟨[(1, 8)], 1, [12, 14], [[12, 14, 18]]⟩,
  ⟨[(3, 8)], 2, [13, 32], [[31, 32, 42], [13, 14, 31]]⟩,
  ⟨[(0, 8)], 2, [3, 8], [[8, 9, 32], [3, 6, 9]]⟩,
  ⟨[(0, 8)], 2, [7, 10], [[10, 11, 13], [7, 8, 11]]⟩,
  ⟨[(0, 5), (1, 5), (2, 8), (3, 9), (4, 9), (5, 7), (6, 7), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[265, 17, 36213897, 136329, 8950921, 17545, 4, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [16], [], [], [], [3], [], [1], [], [0, 1], [], [], [0, 1, 2, 3, 4, 5, 6, 11, 12, 13], [], [6], [], [8], [], [7, 8], [], [], [], [21], [], [10], [9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], [0, 1, 5], [2, 3], [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 19, 20], [0, 1, 2, 3, 4, 5, 11, 12], [15, 16], [12], [21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24], [7, 8, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 19, 20, 23], [0, 1, 2, 3, 4, 5]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0075


open D0075
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0075
namespace Bench.D0089
namespace D0089
noncomputable def patch : Patch := ⟨11, 7, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 16), (1, 17), (2, 3), (2, 16), (3, 4), (3, 13), (3, 16), (4, 5), (4, 13), (5, 6), (5, 11), (5, 13), (6, 7), (6, 11), (7, 8), (7, 11), (7, 12), (8, 9), (8, 12), (9, 10), (9, 12), (9, 14), (9, 15), (10, 15), (10, 17), (11, 12), (11, 13), (11, 14), (12, 14), (13, 14), (13, 15), (13, 16), (14, 15), (15, 16), (15, 17), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 28], [[1, 2, 28]]⟩,
  ⟨[], 1, [27, 38], [[27, 28, 38]]⟩,
  ⟨[(0, 2)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 2, [4, 37], [[4, 5, 39], [37, 38, 39]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 37]]⟩,
  ⟨[(3, 4)], 1, [33, 36], [[33, 34, 36]]⟩,
  ⟨[(1, 4)], 2, [23, 25], [[23, 26, 27], [25, 26, 36]]⟩,
  ⟨[(1, 5)], 1, [30, 31], [[30, 31, 33]]⟩,
  ⟨[(1, 5)], 2, [24, 29], [[24, 25, 32], [29, 31, 32]]⟩,
  ⟨[(5, 6)], 1, [21, 22], [[21, 22, 24]]⟩,
  ⟨[(5, 6)], 2, [18, 19], [[18, 20, 22], [19, 20, 29]]⟩,
  ⟨[(2, 7)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(3, 7)], 2, [6, 9], [[6, 7, 10], [9, 10, 35]]⟩,
  ⟨[], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(1, 8)], 2, [11, 14], [[14, 15, 30], [11, 12, 15]]⟩,
  ⟨[(2, 8)], 2, [13, 16], [[16, 17, 19], [13, 14, 17]]⟩,
  ⟨[(1, 3), (2, 7), (4, 7), (5, 8), (6, 9), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 1124681, 585, 35989833, 69544265, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [], [], [], [20], [], [7], [], [], [5, 7], [], [4], [], [], [3, 4], [], [1], [], [0, 1], [], [], [8], [], [8, 10], [], [], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [0, 1, 9], [2, 3, 4], [0, 1, 8, 9, 10, 11, 12], [8, 10, 11], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 15, 16], [5, 6, 7], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20], [18, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0089


open D0089
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0089
namespace Bench.D0093
namespace D0093
noncomputable def patch : Patch := ⟨11, 7, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 11), (1, 15), (1, 17), (2, 3), (2, 11), (3, 4), (3, 11), (3, 12), (4, 5), (4, 12), (4, 14), (5, 6), (5, 14), (6, 7), (6, 14), (6, 16), (7, 8), (7, 16), (8, 9), (8, 13), (8, 16), (9, 10), (9, 13), (10, 13), (10, 17), (11, 12), (11, 15), (12, 14), (12, 15), (13, 15), (13, 16), (13, 17), (14, 15), (14, 16), (15, 16), (15, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 4, 8], [[3, 4, 8]]⟩,
  ⟨[(1, 2)], 1, [5, 30], [[4, 5, 30]]⟩,
  ⟨[(1, 3)], 1, [7, 10], [[7, 8, 10]]⟩,
  ⟨[(1, 3)], 2, [11, 32], [[10, 11, 29], [29, 30, 32]]⟩,
  ⟨[], 1, [31, 36], [[31, 32, 36]]⟩,
  ⟨[(3, 5)], 2, [9, 14], [[13, 14, 31], [9, 11, 13]]⟩,
  ⟨[(3, 5)], 1, [37, 38], [[36, 37, 38]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 38]]⟩,
  ⟨[(2, 7)], 2, [6, 35], [[33, 35, 39], [5, 6, 39]]⟩,
  ⟨[(6, 7)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [28], [[1, 2, 28]]⟩,
  ⟨[(6, 7)], 2, [27], [[27, 28, 35]]⟩,
  ⟨[(3, 7)], 1, [12, 16], [[12, 14, 16]]⟩,
  ⟨[(5, 7)], 2, [15, 19], [[15, 16, 18], [18, 19, 37]]⟩,
  ⟨[(2, 8)], 1, [23, 24], [[23, 24, 34]]⟩,
  ⟨[(3, 9)], 2, [22, 25], [[22, 23, 26], [25, 26, 27]]⟩,
  ⟨[(2, 8), (3, 9)], 2, [17, 20], [[20, 21, 24], [17, 19, 21]]⟩,
  ⟨[(0, 6), (1, 6), (2, 6), (3, 4), (4, 5), (5, 7), (6, 8), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 2185, 9605769, 17033, 33, 561801, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [], [], [], [], [10], [], [22], [], [20, 22], [], [], [16], [], [], [7], [], [5, 7], [], [], [1], [], [], [0, 1], [], [2], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [18, 20, 22], [21], [15, 16], [18, 19, 20, 21, 22], [0, 1, 4, 5, 6, 7, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 4], [0, 1, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [15, 16, 17, 18, 19, 20, 21, 22], [5, 6, 7], [5, 6, 7, 14, 15, 16, 17, 18, 19, 20, 21, 22], [10, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0093


open D0093
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0093
namespace Bench.D0096
namespace D0096
noncomputable def patch : Patch := ⟨11, 7, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 16), (1, 17), (2, 3), (2, 14), (2, 16), (3, 4), (3, 14), (4, 5), (4, 14), (4, 15), (5, 6), (5, 15), (6, 7), (6, 12), (6, 15), (7, 8), (7, 12), (8, 9), (8, 11), (8, 12), (8, 13), (9, 10), (9, 11), (10, 11), (10, 17), (11, 13), (11, 17), (12, 13), (12, 15), (13, 14), (13, 15), (13, 16), (13, 17), (14, 15), (14, 16), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [29, 30, 36], [[29, 30, 36]]⟩,
  ⟨[], 1, [35, 39], [[35, 36, 39]]⟩,
  ⟨[(2, 3)], 1, [33, 38], [[33, 35, 38]]⟩,
  ⟨[(0, 4)], 1, [22, 24], [[22, 24, 29]]⟩,
  ⟨[(3, 5)], 1, [34, 37], [[33, 34, 37]]⟩,
  ⟨[(3, 6)], 2, [23, 32], [[23, 24, 31], [31, 32, 34]]⟩,
  ⟨[(1, 6)], 1, [27, 28], [[27, 28, 30]]⟩,
  ⟨[], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(2, 6)], 2, [0, 4], [[0, 2, 5], [4, 5, 39]]⟩,
  ⟨[(0, 6)], 2, [3, 7], [[3, 4, 8], [7, 8, 38]]⟩,
  ⟨[(2, 6), (4, 7)], 2, [21, 25], [[21, 22, 26], [25, 26, 27]]⟩,
  ⟨[(5, 7)], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[(1, 7)], 2, [16, 18], [[17, 18, 32], [16, 17, 20]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 18]]⟩,
  ⟨[(3, 8)], 2, [11, 12], [[11, 13, 15], [12, 13, 37]]⟩,
  ⟨[(4, 8)], 2, [6, 9], [[6, 7, 10], [9, 10, 12]]⟩,
  ⟨[(1, 2), (2, 8), (3, 9), (5, 9), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4803145, 150089, 17386057, 137, 8777, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [], [], [], [12], [], [], [10], [], [0], [], [0, 1], [], [], [2], [], [], [2, 4], [], [6], [], [], [6, 7], [], [], [8], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22], [19], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22], [6, 7, 16], [2, 4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18], [2, 4, 5, 6, 7, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 16, 17, 18, 20], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 16, 17, 18, 20, 21], [0, 1, 3], [10, 11], [12, 13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0096


open D0096
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0096
namespace Bench.D0275
namespace D0275
noncomputable def patch : Patch := ⟨11, 7, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 14), (1, 17), (2, 3), (2, 13), (2, 14), (3, 4), (3, 13), (4, 5), (4, 13), (4, 16), (5, 6), (5, 16), (6, 7), (6, 15), (6, 16), (7, 8), (7, 15), (8, 9), (8, 11), (8, 12), (8, 15), (9, 10), (9, 12), (10, 12), (10, 17), (11, 12), (11, 13), (11, 15), (11, 16), (12, 13), (12, 14), (12, 17), (13, 14), (13, 16), (14, 17), (15, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 36], [[33, 34, 36]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 36]]⟩,
  ⟨[], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[(1, 3)], 2, [5, 35], [[4, 5, 38], [34, 35, 38]]⟩,
  ⟨[(0, 4)], 1, [29, 30], [[29, 30, 33]]⟩,
  ⟨[(4, 5)], 1, [22, 23], [[22, 23, 29]]⟩,
  ⟨[(5, 6)], 1, [24, 31], [[22, 24, 31]]⟩,
  ⟨[(4, 6)], 2, [37, 39], [[31, 32, 39], [30, 32, 37]]⟩,
  ⟨[(5, 7)], 1, [21, 26], [[21, 23, 26]]⟩,
  ⟨[(0, 7)], 2, [25, 28], [[25, 26, 27], [27, 28, 35]]⟩,
  ⟨[], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(3, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(6, 7)], 1, [12, 13], [[12, 13, 37]]⟩,
  ⟨[(2, 8)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(2, 8)], 1, [11, 15], [[11, 13, 15]]⟩,
  ⟨[(5, 8)], 2, [14, 17], [[17, 18, 39], [14, 15, 18]]⟩,
  ⟨[(4, 8)], 2, [16, 19], [[19, 20, 24], [16, 17, 20]]⟩,
  ⟨[(0, 6), (2, 7), (3, 7), (4, 5), (6, 8), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4803145, 8997449, 137, 17, 150089, 8777, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [], [], [], [8], [], [], [20], [], [6], [], [5, 6], [], [], [4], [], [], [3, 4], [], [1], [], [], [], [0, 1], [], [12], [10, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [16], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15], [0, 1, 15], [0, 1, 2, 3, 4, 13, 15], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15, 16, 17, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [20, 21], [5, 6, 7], [8, 18], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0275


open D0275
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0275
namespace Bench.D0276
namespace D0276
noncomputable def patch : Patch := ⟨11, 7, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 13), (1, 17), (2, 3), (2, 13), (3, 4), (3, 13), (3, 14), (4, 5), (4, 14), (5, 6), (5, 12), (5, 14), (6, 7), (6, 12), (7, 8), (7, 11), (7, 12), (8, 9), (8, 11), (8, 16), (9, 10), (9, 15), (9, 16), (10, 15), (10, 17), (11, 12), (11, 14), (11, 16), (12, 14), (13, 14), (13, 15), (13, 16), (13, 17), (14, 16), (15, 16), (15, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 28], [[1, 2, 28]]⟩,
  ⟨[], 1, [27, 39], [[27, 28, 39]]⟩,
  ⟨[], 1, [34, 36], [[34, 36, 39]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[0, 2, 5], [4, 5, 36]]⟩,
  ⟨[(0, 3)], 1, [35, 38], [[34, 35, 38]]⟩,
  ⟨[(1, 3)], 2, [24, 26], [[25, 26, 38], [24, 25, 27]]⟩,
  ⟨[(1, 4)], 1, [33, 37], [[33, 35, 37]]⟩,
  ⟨[(1, 5)], 1, [21, 23], [[21, 23, 26]]⟩,
  ⟨[(1, 5)], 2, [22, 30], [[30, 31, 37], [22, 23, 31]]⟩,
  ⟨[(5, 6)], 1, [18, 19], [[18, 19, 22]]⟩,
  ⟨[(5, 6)], 2, [20, 32], [[19, 20, 29], [29, 30, 32]]⟩,
  ⟨[(4, 7)], 1, [9, 10], [[9, 10, 33]]⟩,
  ⟨[(0, 8)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(0, 8)], 1, [8, 12], [[8, 10, 12]]⟩,
  ⟨[(4, 8)], 2, [11, 14], [[11, 12, 15], [14, 15, 32]]⟩,
  ⟨[(6, 8)], 2, [13, 16], [[13, 14, 17], [16, 17, 20]]⟩,
  ⟨[(0, 2), (1, 7), (3, 4), (4, 6), (5, 8), (6, 9), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[600393, 18761, 17, 1097, 35989833, 8726857, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [], [], [], [18], [], [6], [], [5, 6], [], [], [4], [], [], [2, 4], [], [0], [], [], [0, 1], [], [10], [], [], [], [13], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [0, 1, 8], [0, 1, 2, 3, 4, 8, 9], [10, 12], [2, 3, 4], [5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14], [18, 19], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12], [13, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0276


open D0276
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0276
namespace Bench.D0277
namespace D0277
noncomputable def patch : Patch := ⟨11, 7, [(0, 1), (0, 10), (0, 16), (1, 2), (1, 16), (1, 17), (2, 3), (2, 15), (2, 17), (3, 4), (3, 15), (4, 5), (4, 13), (4, 15), (5, 6), (5, 13), (6, 7), (6, 11), (6, 13), (7, 8), (7, 11), (8, 9), (8, 11), (8, 12), (9, 10), (9, 12), (9, 14), (10, 14), (10, 16), (11, 12), (11, 13), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (14, 16), (14, 17), (15, 17), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [25, 26, 32], [[25, 26, 32]]⟩,
  ⟨[(0, 2)], 1, [21, 23], [[21, 23, 25]]⟩,
  ⟨[], 1, [22, 29], [[22, 23, 29]]⟩,
  ⟨[(0, 3)], 2, [30, 33], [[29, 30, 31], [31, 32, 33]]⟩,
  ⟨[(0, 4)], 1, [19, 20], [[19, 20, 22]]⟩,
  ⟨[(3, 4)], 2, [16, 18], [[16, 17, 20], [17, 18, 30]]⟩,
  ⟨[(1, 5)], 1, [24, 27], [[24, 26, 27]]⟩,
  ⟨[(0, 6)], 1, [34, 35], [[33, 34, 35]]⟩,
  ⟨[(0, 7)], 1, [28, 36], [[27, 28, 36]]⟩,
  ⟨[(0, 7)], 2, [38, 39], [[35, 37, 38], [36, 37, 39]]⟩,
  ⟨[(0, 8)], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(0, 7)], 2, [0, 5], [[4, 5, 39], [0, 2, 4]]⟩,
  ⟨[(0, 7)], 2, [3, 7], [[7, 8, 38], [3, 5, 8]]⟩,
  ⟨[(1, 8)], 1, [14, 15], [[14, 15, 18]]⟩,
  ⟨[(6, 8)], 2, [11, 13], [[12, 13, 34], [11, 12, 15]]⟩,
  ⟨[(1, 8)], 2, [6, 9], [[9, 10, 13], [6, 7, 10]]⟩,
  ⟨[(1, 7), (2, 8), (3, 9), (4, 7), (5, 6), (6, 7), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[150089, 8997449, 4681, 69814857, 137, 4, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [], [], [8], [], [], [], [6], [], [1], [], [], [0, 1], [], [3], [], [], [3, 4], [], [15], [], [15, 17], [], [], [21], [], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [15, 17, 20], [3, 4, 16], [3, 4, 15, 16, 17, 18, 20], [21, 22], [3, 4, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 2], [0, 1, 2, 3, 4, 13, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 10, 13, 15, 16, 17, 18, 19, 20, 21, 22], [5, 6], [7, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0277


open D0277
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0277
noncomputable def D0017seed1_0 := weave 16 Bench.D0017.init Bench.D0075.init
noncomputable def D0017seed1_1 := weave 16 Bench.D0089.init Bench.D0093.init
noncomputable def D0017seed1_2 := weave 16 Bench.D0096.init Bench.D0275.init
noncomputable def D0017seed1_3 := weave 16 Bench.D0276.init Bench.D0277.init
noncomputable def D0017seed2_0 := weave 17 D0017seed1_0 D0017seed1_1
noncomputable def D0017seed2_1 := weave 17 D0017seed1_2 D0017seed1_3
noncomputable def D0017seed3_0 := weave 18 D0017seed2_0 D0017seed2_1
theorem D0017v0 : Verified Wide11x3.dims Wide11x3.wires D0017seed3_0 0 D0017seed3_0 := start _ _ _
theorem D0017ck11 : checkChunk Wide11x3.dims Wide11x3.wires (validMask Wide11x3.dims) 11 D0017seed3_0 = true := by decide +kernel
theorem D0017v11 : Verified Wide11x3.dims Wide11x3.wires D0017seed3_0 11 (validMask Wide11x3.dims) := chunk_verified (n:=11) Wide11x3.good Wide11x3.perm D0017v0 D0017ck11
theorem D0017split3_0 : Full Wide11x2.dims Wide11x2.wires D0017seed2_0 11 ∧ Full Wide11x2.dims Wide11x2.wires D0017seed2_1 11 :=
  split_batch (n:=18) Wide11x2.good Wide11x3.good Wide11x3.mapped rfl D0017v11
theorem D0017split2_0 : Full Wide11x1.dims Wide11x1.wires D0017seed1_0 11 ∧ Full Wide11x1.dims Wide11x1.wires D0017seed1_1 11 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0017split3_0.1
theorem D0017split2_1 : Full Wide11x1.dims Wide11x1.wires D0017seed1_2 11 ∧ Full Wide11x1.dims Wide11x1.wires D0017seed1_3 11 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0017split3_0.2
theorem D0017split1_0 : Full gs net Bench.D0017.init 11 ∧ Full gs net Bench.D0075.init 11 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0017split2_0.1
theorem D0017split1_1 : Full gs net Bench.D0089.init 11 ∧ Full gs net Bench.D0093.init 11 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0017split2_0.2
theorem D0017split1_2 : Full gs net Bench.D0096.init 11 ∧ Full gs net Bench.D0275.init 11 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0017split2_1.1
theorem D0017split1_3 : Full gs net Bench.D0276.init 11 ∧ Full gs net Bench.D0277.init 11 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0017split2_1.2
theorem Bench.D0017.result : Certified Bench.D0017.D0017.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0017.program_ok routing D0017split1_0.1
#print axioms Bench.D0017.result
theorem Bench.D0075.result : Certified Bench.D0075.D0075.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0075.program_ok routing D0017split1_0.2
#print axioms Bench.D0075.result
theorem Bench.D0089.result : Certified Bench.D0089.D0089.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0089.program_ok routing D0017split1_1.1
#print axioms Bench.D0089.result
theorem Bench.D0093.result : Certified Bench.D0093.D0093.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0093.program_ok routing D0017split1_1.2
#print axioms Bench.D0093.result
theorem Bench.D0096.result : Certified Bench.D0096.D0096.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0096.program_ok routing D0017split1_2.1
#print axioms Bench.D0096.result
theorem Bench.D0275.result : Certified Bench.D0275.D0275.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0275.program_ok routing D0017split1_2.2
#print axioms Bench.D0275.result
theorem Bench.D0276.result : Certified Bench.D0276.D0276.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0276.program_ok routing D0017split1_3.1
#print axioms Bench.D0276.result
theorem Bench.D0277.result : Certified Bench.D0277.D0277.patch 11 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0277.program_ok routing D0017split1_3.2
#print axioms Bench.D0277.result
