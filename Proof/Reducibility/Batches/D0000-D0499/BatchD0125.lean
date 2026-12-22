import Wide11x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D0125
namespace D0125
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 13), (1, 15), (1, 18), (2, 3), (2, 13), (3, 4), (3, 13), (3, 14), (4, 5), (4, 14), (5, 6), (5, 12), (5, 14), (6, 7), (6, 11), (6, 12), (7, 8), (7, 11), (7, 17), (8, 9), (8, 16), (8, 17), (9, 10), (9, 16), (10, 16), (10, 18), (11, 12), (11, 15), (11, 17), (12, 13), (12, 14), (12, 15), (13, 14), (13, 15), (15, 16), (15, 17), (15, 18), (16, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [30, 31, 35], [[30, 31, 35]]⟩,
  ⟨[(1, 2)], 1, [32, 39], [[31, 32, 39]]⟩,
  ⟨[(0, 3)], 1, [18, 19], [[18, 19, 30]]⟩,
  ⟨[(2, 4)], 2, [17, 22], [[17, 18, 21], [21, 22, 32]]⟩,
  ⟨[(2, 4)], 1, [14, 15], [[14, 15, 19]]⟩,
  ⟨[(1, 5)], 1, [33, 37], [[33, 35, 37]]⟩,
  ⟨[(1, 6)], 2, [16, 36], [[15, 16, 34], [33, 34, 36]]⟩,
  ⟨[(1, 6)], 1, [4, 5], [[4, 5, 37]]⟩,
  ⟨[], 1, [6, 40], [[5, 6, 40]]⟩,
  ⟨[(0, 7)], 2, [41, 42], [[38, 40, 42], [38, 39, 41]]⟩,
  ⟨[(0, 8)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [29], [[1, 2, 29]]⟩,
  ⟨[(0, 8)], 2, [28], [[28, 29, 42]]⟩,
  ⟨[(2, 8)], 2, [20, 24], [[24, 25, 41], [20, 22, 25]]⟩,
  ⟨[(2, 7)], 2, [23, 26], [[23, 24, 27], [26, 27, 28]]⟩,
  ⟨[(5, 8)], 1, [12, 13], [[12, 13, 16]]⟩,
  ⟨[(1, 8)], 2, [9, 10], [[9, 11, 13], [10, 11, 36]]⟩,
  ⟨[(6, 8)], 2, [3, 7], [[3, 4, 8], [7, 8, 10]]⟩,
  ⟨[(1, 8), (2, 9), (3, 6), (4, 8), (5, 8), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[283273, 37513, 17, 2185, 33, 17977993, 4346505, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [], [11], [], [0], [], [0, 1], [], [], [2], [], [], [2, 4], [], [], [19], [], [20], [], [], [], [8], [], [5], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [19, 22], [0, 1, 2, 3, 4, 15, 16, 17, 18, 19, 22, 24], [20, 21], [0, 1, 2, 3, 4, 16, 17], [2, 4, 16], [0, 1, 2, 3, 4, 15, 16, 17, 18], [0, 1, 3], [15], [0, 1, 2, 3, 4, 7, 8, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [11, 14], [7, 8], [0, 1, 2, 3, 4, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0125


open D0125
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0125
namespace Bench.D0126
namespace D0126
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 17), (3, 4), (3, 14), (3, 17), (4, 5), (4, 11), (4, 14), (4, 15), (5, 6), (5, 11), (6, 7), (6, 11), (6, 16), (7, 8), (7, 16), (8, 9), (8, 12), (8, 16), (9, 10), (9, 12), (9, 13), (10, 13), (10, 18), (11, 12), (11, 15), (11, 16), (12, 13), (12, 15), (12, 16), (13, 14), (13, 15), (13, 17), (13, 18), (14, 15), (14, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 42], [[4, 5, 42]]⟩,
  ⟨[(0, 2)], 2, [28, 38], [[38, 39, 42], [28, 29, 39]]⟩,
  ⟨[], 1, [36, 41], [[36, 38, 41]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 41]]⟩,
  ⟨[(4, 5)], 1, [8, 13], [[8, 9, 13]]⟩,
  ⟨[(3, 5)], 2, [14, 37], [[13, 14, 40], [36, 37, 40]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 37]]⟩,
  ⟨[(5, 6)], 2, [12, 30], [[30, 31, 34], [12, 14, 31]]⟩,
  ⟨[(2, 6), (5, 7)], 2, [25, 26], [[26, 27, 33], [25, 27, 28]]⟩,
  ⟨[(5, 7)], 1, [32, 35], [[30, 32, 35]]⟩,
  ⟨[(5, 7)], 2, [22, 24], [[23, 24, 35], [22, 23, 26]]⟩,
  ⟨[(2, 8)], 1, [11, 16], [[11, 12, 16]]⟩,
  ⟨[(5, 8)], 2, [15, 19], [[15, 16, 18], [18, 19, 32]]⟩,
  ⟨[(0, 8), (4, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(2, 8), (4, 9)], 2, [17, 20], [[20, 21, 24], [17, 19, 21]]⟩,
  ⟨[(0, 1), (1, 2), (2, 4), (4, 5), (6, 8), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4425, 9603401, 139626825, 585, 16713, 559433, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [23], [], [2], [], [], [2, 3], [], [], [17], [], [], [6], [], [4, 6], [], [], [1], [], [], [0, 1], [], [8], [], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 4, 5, 6, 7, 9], [13], [4, 5, 6], [8, 10], [0, 1, 4, 5, 6, 7, 9, 12, 13], [0, 1, 7], [0, 1, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17], [0, 1, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23], [15, 17], [2, 3, 18], [22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0126


open D0126
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0126
namespace Bench.D0128
namespace D0128
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 19), (1, 2), (1, 12), (1, 18), (1, 19), (2, 3), (2, 12), (3, 4), (3, 11), (3, 12), (4, 5), (4, 11), (5, 6), (5, 11), (5, 13), (5, 17), (6, 7), (6, 13), (6, 16), (7, 8), (7, 16), (8, 9), (8, 14), (8, 16), (9, 10), (9, 14), (9, 15), (10, 15), (10, 19), (11, 12), (11, 17), (11, 18), (12, 18), (13, 14), (13, 15), (13, 16), (13, 17), (14, 15), (14, 16), (15, 17), (15, 18), (15, 19), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [15, 17, 32], [[15, 17, 32]]⟩,
  ⟨[], 1, [33, 44], [[32, 33, 44]]⟩,
  ⟨[], 1, [41, 42], [[41, 42, 44]]⟩,
  ⟨[(1, 4)], 2, [16, 36], [[36, 38, 41], [16, 17, 38]]⟩,
  ⟨[(2, 4)], 1, [31, 34], [[31, 33, 34]]⟩,
  ⟨[(0, 5)], 1, [12, 13], [[12, 13, 15]]⟩,
  ⟨[(4, 5)], 2, [9, 11], [[9, 10, 13], [10, 11, 31]]⟩,
  ⟨[(0, 6)], 1, [4, 5], [[4, 5, 34]]⟩,
  ⟨[(1, 6)], 2, [6, 43], [[5, 6, 45], [42, 43, 45]]⟩,
  ⟨[(0, 6), (1, 7)], 2, [3, 7], [[3, 4, 8], [7, 8, 11]]⟩,
  ⟨[(0, 7)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [30], [[1, 2, 30]]⟩,
  ⟨[(1, 7)], 2, [29], [[29, 30, 43]]⟩,
  ⟨[(2, 7)], 1, [35, 39], [[35, 36, 39]]⟩,
  ⟨[(2, 7)], 2, [26, 27], [[27, 28, 39], [26, 28, 29]]⟩,
  ⟨[(2, 8)], 1, [37, 40], [[35, 37, 40]]⟩,
  ⟨[(3, 9)], 2, [14, 20], [[14, 16, 19], [19, 20, 37]]⟩,
  ⟨[(2, 8), (3, 9)], 2, [23, 25], [[23, 24, 27], [24, 25, 40]]⟩,
  ⟨[(3, 8)], 2, [18, 21], [[21, 22, 25], [18, 20, 22]]⟩,
  ⟨[(0, 1), (1, 6), (2, 6), (3, 5), (5, 6), (6, 8), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1161, 17, 70281, 19157641, 279204489, 1069705, 135817, 33, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [], [12], [], [13], [], [], [13, 14], [], [18], [], [18, 20], [], [], [], [4], [], [], [1], [], [], [0, 1], [], [2], [], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [13, 14, 19], [18, 20, 26], [13, 14, 17, 19, 21], [17], [0, 1, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 9], [4, 5], [23], [2, 7], [0, 1, 3], [0, 1, 2, 3, 4, 5, 6, 7, 9, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 9, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [13, 14, 17, 18, 19, 20, 21, 25, 26], [12, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0128


open D0128
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0128
namespace Bench.D0145
namespace D0145
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 12), (1, 18), (2, 3), (2, 12), (3, 4), (3, 12), (3, 15), (4, 5), (4, 15), (5, 6), (5, 15), (5, 16), (5, 17), (6, 7), (6, 13), (6, 17), (7, 8), (7, 13), (8, 9), (8, 13), (8, 14), (9, 10), (9, 14), (10, 14), (10, 18), (11, 12), (11, 13), (11, 14), (11, 16), (11, 17), (11, 18), (12, 15), (12, 16), (12, 18), (13, 14), (13, 17), (14, 18), (15, 16), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [18, 19, 39], [[18, 19, 39]]⟩,
  ⟨[], 1, [30, 33], [[30, 33, 39]]⟩,
  ⟨[], 1, [32, 42], [[32, 33, 42]]⟩,
  ⟨[(1, 3)], 2, [13, 15], [[13, 16, 19], [15, 16, 42]]⟩,
  ⟨[(1, 4)], 1, [29, 36], [[29, 32, 36]]⟩,
  ⟨[(4, 5)], 1, [34, 37], [[29, 34, 37]]⟩,
  ⟨[(2, 6)], 2, [38, 40], [[31, 34, 40], [30, 31, 38]]⟩,
  ⟨[(5, 6)], 1, [23, 24], [[23, 24, 38]]⟩,
  ⟨[(0, 7)], 2, [17, 20], [[20, 21, 23], [17, 18, 21]]⟩,
  ⟨[(5, 7)], 1, [27, 28], [[27, 28, 40]]⟩,
  ⟨[], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(2, 7)], 2, [0, 4], [[0, 2, 5], [4, 5, 37]]⟩,
  ⟨[(0, 7), (2, 8)], 2, [22, 25], [[22, 24, 26], [25, 26, 27]]⟩,
  ⟨[(1, 7), (4, 8)], 2, [14, 35], [[14, 15, 41], [35, 36, 41]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 35]]⟩,
  ⟨[(7, 8)], 2, [8, 11], [[8, 10, 12], [11, 12, 14]]⟩,
  ⟨[(2, 8), (7, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(1, 8), (2, 9), (3, 9), (4, 7), (5, 9), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[536870929, 17, 272713, 17967433, 1097, 35145, 67913, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [9], [], [0], [], [0, 1], [], [], [2], [], [2, 3], [], [], [], [], [20], [], [14], [], [13, 14], [], [], [7], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [0, 1, 2, 3, 4, 5, 6, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 19], [0, 1, 2, 3, 4, 5, 6, 19, 21, 22], [9, 10, 18], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6], [9, 10], [13, 14, 15], [20, 24], [0, 1, 2, 3, 4, 5, 6, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [2, 3, 5], [21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0145


open D0145
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0145
namespace Bench.D0146
namespace D0146
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 12), (1, 18), (2, 3), (2, 12), (3, 4), (3, 11), (3, 12), (4, 5), (4, 11), (5, 6), (5, 11), (5, 13), (6, 7), (6, 13), (7, 8), (7, 13), (7, 15), (8, 9), (8, 15), (8, 17), (9, 10), (9, 16), (9, 17), (10, 16), (10, 18), (11, 12), (11, 13), (11, 14), (11, 15), (12, 14), (12, 18), (13, 15), (14, 15), (14, 16), (14, 17), (14, 18), (15, 17), (16, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 28], [[1, 2, 28]]⟩,
  ⟨[], 1, [27, 42], [[27, 28, 42]]⟩,
  ⟨[], 1, [37, 39], [[37, 39, 42]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 39]]⟩,
  ⟨[(0, 3)], 2, [0, 4], [[4, 5, 34], [0, 2, 5]]⟩,
  ⟨[(2, 4)], 1, [38, 41], [[37, 38, 41]]⟩,
  ⟨[(1, 4)], 2, [24, 26], [[24, 25, 27], [25, 26, 41]]⟩,
  ⟨[(0, 5)], 1, [29, 31], [[29, 31, 33]]⟩,
  ⟨[(1, 5)], 2, [32, 40], [[31, 32, 36], [36, 38, 40]]⟩,
  ⟨[(0, 5)], 2, [21, 22], [[22, 23, 40], [21, 23, 26]]⟩,
  ⟨[], 1, [18, 20], [[18, 20, 22]]⟩,
  ⟨[(0, 6)], 2, [19, 30], [[30, 32, 35], [19, 20, 35]]⟩,
  ⟨[(1, 7)], 1, [9, 10], [[9, 10, 29]]⟩,
  ⟨[(2, 7)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(2, 8)], 1, [8, 12], [[8, 9, 12]]⟩,
  ⟨[(1, 8)], 2, [11, 15], [[11, 12, 14], [14, 15, 30]]⟩,
  ⟨[(6, 8)], 2, [13, 16], [[16, 17, 19], [13, 15, 17]]⟩,
  ⟨[(0, 3), (1, 7), (3, 7), (4, 6), (5, 8), (6, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 17, 35145, 2147484233, 1124681, 35989833, 8726857, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [20], [], [6], [], [], [5, 6], [], [4], [], [2, 4], [], [], [1], [], [0, 1], [], [], [10], [], [], [], [12], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [5, 6, 7], [2, 3, 4], [], [0, 1, 2, 3, 4, 8, 9], [5, 6, 7, 15], [19, 20], [0, 1, 9], [0, 1, 2, 3, 4, 8, 9, 13], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 17, 18], [0, 1, 2, 3, 4, 8, 9, 10, 11, 13, 14], [5, 6, 7, 15, 19, 20, 21], [10, 11], [12, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0146


open D0146
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0146
namespace Bench.D0147
namespace D0147
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 13), (1, 18), (2, 3), (2, 13), (2, 17), (3, 4), (3, 16), (3, 17), (4, 5), (4, 16), (5, 6), (5, 14), (5, 16), (6, 7), (6, 11), (6, 14), (7, 8), (7, 11), (8, 9), (8, 11), (8, 12), (9, 10), (9, 12), (10, 12), (10, 18), (11, 12), (11, 14), (11, 15), (12, 13), (12, 15), (12, 18), (13, 15), (13, 17), (13, 18), (14, 15), (14, 16), (15, 16), (15, 17), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [7, 8, 36], [[7, 8, 36]]⟩,
  ⟨[(1, 2)], 1, [6, 11], [[6, 8, 11]]⟩,
  ⟨[], 1, [10, 42], [[10, 11, 42]]⟩,
  ⟨[(1, 3)], 2, [35, 40], [[40, 41, 42], [35, 36, 41]]⟩,
  ⟨[(3, 4)], 1, [32, 33], [[32, 33, 35]]⟩,
  ⟨[(4, 5)], 1, [34, 37], [[32, 34, 37]]⟩,
  ⟨[(0, 5)], 2, [3, 5], [[3, 4, 7], [4, 5, 37]]⟩,
  ⟨[(4, 6)], 1, [29, 31], [[29, 31, 33]]⟩,
  ⟨[(3, 6)], 2, [30, 39], [[38, 39, 40], [30, 31, 38]]⟩,
  ⟨[(0, 7)], 1, [27, 28], [[27, 28, 34]]⟩,
  ⟨[], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(4, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(0, 7)], 1, [15, 16], [[15, 16, 39]]⟩,
  ⟨[(6, 8)], 2, [14, 18], [[18, 19, 30], [14, 15, 19]]⟩,
  ⟨[(1, 7), (6, 8)], 2, [9, 12], [[9, 10, 13], [12, 13, 16]]⟩,
  ⟨[(6, 8)], 1, [17, 21], [[17, 18, 21]]⟩,
  ⟨[(3, 8)], 2, [20, 24], [[23, 24, 29], [20, 21, 23]]⟩,
  ⟨[(4, 8)], 2, [22, 25], [[22, 24, 26], [25, 26, 27]]⟩,
  ⟨[(1, 5), (3, 7), (4, 6), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[283209, 17977929, 17, 37449, 2147766857, 1097, 265, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [10], [], [16], [], [], [], [23], [], [5], [], [], [5, 6], [], [], [8], [], [4], [], [3, 4], [], [], [0], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [2, 3, 4], [7, 8], [], [2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24], [2, 3, 4, 15], [2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [5, 6, 7, 8, 9, 13, 14, 16, 20, 21, 22, 23, 24], [16, 24], [10, 17], [7, 8, 14], [5, 6, 9], [5, 6, 7, 8, 9, 13, 14], [5, 6, 7, 8, 9, 13, 14, 20, 22, 23], [22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0147


open D0147
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0147
namespace Bench.D0148
namespace D0148
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 16), (2, 17), (3, 4), (3, 15), (3, 16), (4, 5), (4, 15), (5, 6), (5, 12), (5, 15), (6, 7), (6, 12), (7, 8), (7, 11), (7, 12), (8, 9), (8, 11), (9, 10), (9, 11), (9, 13), (10, 13), (10, 18), (11, 12), (11, 13), (12, 13), (12, 14), (12, 15), (13, 14), (13, 18), (14, 15), (14, 16), (14, 17), (14, 18), (15, 16), (16, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 28], [[1, 2, 28]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 42], [[4, 5, 42]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 42]]⟩,
  ⟨[(0, 3)], 2, [27, 34], [[34, 35, 39], [27, 28, 35]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 34]]⟩,
  ⟨[(0, 5)], 1, [37, 41], [[37, 38, 41]]⟩,
  ⟨[(0, 6)], 2, [33, 40], [[32, 33, 36], [36, 37, 40]]⟩,
  ⟨[(0, 5), (2, 6)], 2, [3, 7], [[3, 4, 8], [7, 8, 41]]⟩,
  ⟨[(2, 5)], 2, [6, 10], [[6, 7, 11], [10, 11, 40]]⟩,
  ⟨[(0, 6)], 1, [15, 16], [[15, 16, 33]]⟩,
  ⟨[(0, 6)], 2, [9, 12], [[9, 10, 13], [12, 13, 16]]⟩,
  ⟨[(4, 7)], 1, [29, 30], [[29, 30, 31]]⟩,
  ⟨[(3, 7)], 2, [24, 25], [[25, 26, 30], [24, 26, 27]]⟩,
  ⟨[(3, 8)], 1, [20, 21], [[20, 21, 29]]⟩,
  ⟨[(0, 8)], 2, [14, 17], [[14, 15, 18], [17, 18, 21]]⟩,
  ⟨[(0, 8), (3, 9)], 2, [19, 22], [[19, 20, 23], [22, 23, 25]]⟩,
  ⟨[(0, 1), (1, 2), (2, 5), (3, 6), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1200713, 37449, 71979593, 4295004745, 1097, 137, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [23], [], [], [13], [], [], [11], [], [8], [], [], [8, 9], [], [2], [], [], [2, 3], [], [0], [], [0, 1], [], [6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [2, 3, 4], [0, 1, 5], [0, 1, 2, 3, 4, 5, 7], [], [8, 9, 10], [0, 1, 2, 3, 4, 5, 7, 18], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23], [8, 9, 10, 15], [8, 9, 10, 11, 12, 15, 16], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23], [11, 12], [13, 14], [22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0148


open D0148
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0148
namespace Bench.D0149
namespace D0149
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 15), (2, 17), (3, 4), (3, 15), (4, 5), (4, 11), (4, 15), (5, 6), (5, 11), (6, 7), (6, 11), (6, 13), (7, 8), (7, 13), (7, 14), (8, 9), (8, 14), (8, 16), (9, 10), (9, 16), (10, 16), (10, 18), (11, 12), (11, 13), (11, 15), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (14, 16), (15, 17), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [19, 21, 23], [[19, 21, 23]]⟩,
  ⟨[], 1, [24, 38], [[23, 24, 38]]⟩,
  ⟨[], 1, [33, 35], [[33, 35, 38]]⟩,
  ⟨[(1, 4)], 2, [20, 32], [[32, 33, 37], [20, 21, 37]]⟩,
  ⟨[(1, 4)], 1, [36, 40], [[35, 36, 40]]⟩,
  ⟨[(4, 5)], 1, [34, 39], [[34, 36, 39]]⟩,
  ⟨[(1, 6)], 2, [30, 31], [[29, 31, 34], [29, 30, 32]]⟩,
  ⟨[(3, 6)], 2, [16, 17], [[17, 18, 30], [16, 18, 20]]⟩,
  ⟨[(4, 6)], 1, [41, 42], [[40, 41, 42]]⟩,
  ⟨[(6, 7)], 1, [27, 28], [[27, 28, 41]]⟩,
  ⟨[(2, 8)], 2, [22, 25], [[22, 24, 26], [25, 26, 27]]⟩,
  ⟨[(2, 8)], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(6, 7)], 2, [0, 4], [[0, 2, 5], [4, 5, 42]]⟩,
  ⟨[(1, 7)], 2, [3, 7], [[7, 8, 39], [3, 4, 8]]⟩,
  ⟨[(4, 8)], 1, [14, 15], [[14, 15, 17]]⟩,
  ⟨[(3, 8)], 2, [11, 13], [[11, 12, 15], [12, 13, 31]]⟩,
  ⟨[(4, 8)], 2, [6, 9], [[6, 7, 10], [9, 10, 13]]⟩,
  ⟨[(0, 1), (1, 7), (2, 8), (3, 9), (5, 9), (6, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 536875593, 281161, 2181705, 137, 17386057, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [7], [], [], [6], [], [0], [], [], [0, 1], [], [2], [], [2, 4], [], [], [15], [], [], [24], [], [], [10], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [2, 4, 14], [0, 1, 3], [2, 4, 14, 17], [2, 4, 14, 15, 17, 20, 21], [0, 1, 3, 16], [2, 4, 14, 15, 17, 20, 21, 22, 23, 24], [0, 1, 3, 5, 6, 16, 18], [15, 21], [23, 24], [5, 6], [0, 1, 2, 3, 4, 5, 6, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [7, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0149


open D0149
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0149
noncomputable def D0125seed1_0 := weave 16 Bench.D0125.init Bench.D0126.init
noncomputable def D0125seed1_1 := weave 16 Bench.D0128.init Bench.D0145.init
noncomputable def D0125seed1_2 := weave 16 Bench.D0146.init Bench.D0147.init
noncomputable def D0125seed1_3 := weave 16 Bench.D0148.init Bench.D0149.init
noncomputable def D0125seed2_0 := weave 17 D0125seed1_0 D0125seed1_1
noncomputable def D0125seed2_1 := weave 17 D0125seed1_2 D0125seed1_3
noncomputable def D0125seed3_0 := weave 18 D0125seed2_0 D0125seed2_1
theorem D0125v0 : Verified Wide11x3.dims Wide11x3.wires D0125seed3_0 0 D0125seed3_0 := start _ _ _
theorem D0125ck6 : checkChunk Wide11x3.dims Wide11x3.wires (validMask Wide11x3.dims) 6 D0125seed3_0 = true := by decide +kernel
theorem D0125v6 : Verified Wide11x3.dims Wide11x3.wires D0125seed3_0 6 (validMask Wide11x3.dims) := chunk_verified (n:=6) Wide11x3.good Wide11x3.perm D0125v0 D0125ck6
theorem D0125split3_0 : Full Wide11x2.dims Wide11x2.wires D0125seed2_0 6 ∧ Full Wide11x2.dims Wide11x2.wires D0125seed2_1 6 :=
  split_batch (n:=18) Wide11x2.good Wide11x3.good Wide11x3.mapped rfl D0125v6
theorem D0125split2_0 : Full Wide11x1.dims Wide11x1.wires D0125seed1_0 6 ∧ Full Wide11x1.dims Wide11x1.wires D0125seed1_1 6 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0125split3_0.1
theorem D0125split2_1 : Full Wide11x1.dims Wide11x1.wires D0125seed1_2 6 ∧ Full Wide11x1.dims Wide11x1.wires D0125seed1_3 6 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0125split3_0.2
theorem D0125split1_0 : Full gs net Bench.D0125.init 6 ∧ Full gs net Bench.D0126.init 6 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0125split2_0.1
theorem D0125split1_1 : Full gs net Bench.D0128.init 6 ∧ Full gs net Bench.D0145.init 6 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0125split2_0.2
theorem D0125split1_2 : Full gs net Bench.D0146.init 6 ∧ Full gs net Bench.D0147.init 6 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0125split2_1.1
theorem D0125split1_3 : Full gs net Bench.D0148.init 6 ∧ Full gs net Bench.D0149.init 6 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0125split2_1.2
theorem Bench.D0125.result : Certified Bench.D0125.D0125.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0125.program_ok routing D0125split1_0.1
#print axioms Bench.D0125.result
theorem Bench.D0126.result : Certified Bench.D0126.D0126.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0126.program_ok routing D0125split1_0.2
#print axioms Bench.D0126.result
theorem Bench.D0128.result : Certified Bench.D0128.D0128.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0128.program_ok routing D0125split1_1.1
#print axioms Bench.D0128.result
theorem Bench.D0145.result : Certified Bench.D0145.D0145.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0145.program_ok routing D0125split1_1.2
#print axioms Bench.D0145.result
theorem Bench.D0146.result : Certified Bench.D0146.D0146.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0146.program_ok routing D0125split1_2.1
#print axioms Bench.D0146.result
theorem Bench.D0147.result : Certified Bench.D0147.D0147.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0147.program_ok routing D0125split1_2.2
#print axioms Bench.D0147.result
theorem Bench.D0148.result : Certified Bench.D0148.D0148.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0148.program_ok routing D0125split1_3.1
#print axioms Bench.D0148.result
theorem Bench.D0149.result : Certified Bench.D0149.D0149.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0149.program_ok routing D0125split1_3.2
#print axioms Bench.D0149.result
