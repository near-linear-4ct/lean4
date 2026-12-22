import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0026
namespace D0026
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 18), (1, 2), (1, 18), (1, 19), (2, 3), (2, 16), (2, 17), (2, 19), (3, 4), (3, 14), (3, 16), (4, 5), (4, 14), (5, 6), (5, 14), (5, 15), (6, 7), (6, 15), (7, 8), (7, 12), (7, 15), (8, 9), (8, 12), (9, 10), (9, 12), (9, 13), (9, 17), (10, 11), (10, 13), (11, 13), (11, 18), (12, 15), (12, 16), (12, 17), (13, 17), (13, 18), (13, 19), (14, 15), (14, 16), (15, 16), (16, 17), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 35, 42], [[34, 35, 42]]⟩,
  ⟨[(1, 2)], 1, [26, 28], [[26, 28, 35]]⟩,
  ⟨[(1, 3)], 1, [7, 8], [[7, 8, 42]]⟩,
  ⟨[], 1, [9, 43], [[8, 9, 43]]⟩,
  ⟨[(1, 4)], 2, [27, 38], [[36, 38, 43], [27, 28, 36]]⟩,
  ⟨[], 1, [37, 44], [[37, 38, 44]]⟩,
  ⟨[(1, 5)], 2, [3, 4], [[3, 5, 9], [4, 5, 44]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 4]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(1, 6)], 2, [31], [[31, 32, 37]]⟩,
  ⟨[(0, 6)], 1, [33, 41], [[33, 34, 41]]⟩,
  ⟨[(6, 7)], 1, [21, 22], [[21, 22, 33]]⟩,
  ⟨[(2, 8)], 2, [20, 23], [[23, 24, 26], [20, 21, 24]]⟩,
  ⟨[(3, 8)], 1, [6, 12], [[6, 7, 12]]⟩,
  ⟨[(6, 8)], 2, [11, 39], [[11, 12, 40], [39, 40, 41]]⟩,
  ⟨[(0, 8), (4, 9)], 2, [25, 29], [[29, 30, 31], [25, 27, 30]]⟩,
  ⟨[(4, 9)], 1, [16, 17], [[16, 17, 39]]⟩,
  ⟨[(2, 9)], 2, [15, 18], [[15, 17, 19], [18, 19, 22]]⟩,
  ⟨[(0, 9), (2, 10)], 2, [10, 13], [[13, 14, 16], [10, 11, 14]]⟩,
  ⟨[(0, 1), (1, 5), (2, 6), (3, 9), (4, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2401353, 143959113, 2121, 140361, 137, 265, 4, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [16], [], [], [], [], [17], [], [], [9], [], [1], [], [0, 1], [], [], [2], [], [], [2, 3], [], [11], [], [10, 11], [], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 23, 24, 25], [], [6], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [2, 3, 12], [0, 1, 2, 3, 4, 7, 8, 9, 12, 13], [0, 1, 2, 3, 4, 7, 8, 9, 12, 13, 23, 25], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 21, 23, 24, 25], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 17, 20, 21, 22, 23, 24, 25], [0, 1, 4], [7, 9], [0, 1, 4, 7, 8, 9], [23], [17, 22], [16, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0026


open D0026
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0026
namespace Bench.D0027
namespace D0027
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 14), (2, 17), (2, 18), (3, 4), (3, 14), (4, 5), (4, 12), (4, 14), (5, 6), (5, 12), (6, 7), (6, 12), (6, 13), (7, 8), (7, 13), (8, 9), (8, 13), (8, 15), (9, 10), (9, 15), (9, 16), (9, 17), (10, 11), (10, 16), (11, 16), (11, 19), (12, 13), (12, 14), (12, 15), (13, 15), (14, 15), (14, 17), (15, 17), (16, 17), (16, 18), (16, 19), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[], 1, [31, 42], [[31, 32, 42]]⟩,
  ⟨[(0, 2)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 2, [4, 41], [[4, 5, 44], [41, 42, 44]]⟩,
  ⟨[(2, 3)], 1, [3, 9], [[3, 4, 9]]⟩,
  ⟨[(2, 3)], 2, [8, 40], [[8, 9, 43], [40, 41, 43]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 40]]⟩,
  ⟨[(1, 5)], 2, [25, 29], [[25, 27, 30], [29, 30, 31]]⟩,
  ⟨[(1, 5)], 1, [26, 39], [[26, 28, 39]]⟩,
  ⟨[(3, 5)], 2, [7, 37], [[37, 38, 39], [7, 8, 38]]⟩,
  ⟨[(3, 6)], 1, [22, 24], [[22, 24, 26]]⟩,
  ⟨[], 1, [23, 36], [[23, 24, 36]]⟩,
  ⟨[(3, 7)], 2, [33, 34], [[33, 35, 36], [34, 35, 37]]⟩,
  ⟨[(5, 8)], 1, [6, 11], [[6, 7, 11]]⟩,
  ⟨[(5, 8)], 2, [10, 13], [[10, 11, 14], [13, 14, 34]]⟩,
  ⟨[(7, 9)], 1, [18, 19], [[18, 19, 33]]⟩,
  ⟨[(7, 10)], 2, [12, 15], [[15, 16, 18], [12, 13, 16]]⟩,
  ⟨[(3, 9), (7, 10)], 2, [17, 20], [[17, 19, 21], [20, 21, 23]]⟩,
  ⟨[(1, 2), (2, 5), (3, 8), (4, 8), (5, 7), (6, 9), (7, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9289, 562249, 137, 17994825, 139629641, 265, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [23], [], [], [], [20], [], [7], [], [], [5, 7], [], [3], [], [2, 3], [], [], [0], [], [0, 1], [], [], [11], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [], [15], [15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [2, 3, 4], [5, 6, 7], [0, 1, 2, 3, 4, 8, 10], [0, 1, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23], [18, 20], [21, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0027


open D0027
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0027
namespace Bench.D0131
namespace D0131
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 13), (1, 20), (2, 3), (2, 12), (2, 13), (2, 16), (3, 4), (3, 15), (3, 16), (4, 5), (4, 15), (5, 6), (5, 15), (5, 19), (6, 7), (6, 12), (6, 18), (6, 19), (7, 8), (7, 18), (8, 9), (8, 17), (8, 18), (9, 10), (9, 17), (10, 11), (10, 14), (10, 17), (11, 14), (11, 20), (12, 13), (12, 16), (12, 18), (12, 19), (13, 14), (13, 17), (13, 18), (13, 20), (14, 17), (14, 20), (15, 16), (15, 19), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 33], [[1, 2, 33]]⟩,
  ⟨[], 1, [32, 43], [[32, 33, 43]]⟩,
  ⟨[], 1, [38, 41], [[38, 41, 43]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 41], [0, 2, 5]]⟩,
  ⟨[(0, 3)], 1, [39, 42], [[38, 39, 42]]⟩,
  ⟨[(3, 4)], 1, [40, 47], [[39, 40, 47]]⟩,
  ⟨[(4, 5)], 1, [34, 36], [[34, 36, 40]]⟩,
  ⟨[(0, 6)], 2, [3, 7], [[3, 4, 8], [7, 8, 34]]⟩,
  ⟨[(1, 5), (3, 6)], 2, [29, 31], [[30, 31, 42], [29, 30, 32]]⟩,
  ⟨[(3, 6)], 1, [9, 35], [[7, 9, 35]]⟩,
  ⟨[], 1, [37, 46], [[35, 37, 46]]⟩,
  ⟨[(0, 8)], 2, [20, 21], [[19, 20, 36], [19, 21, 37]]⟩,
  ⟨[(0, 8)], 1, [44, 45], [[44, 45, 46]]⟩,
  ⟨[(0, 8)], 2, [15, 16], [[16, 17, 45], [15, 17, 21]]⟩,
  ⟨[(0, 8), (6, 9)], 2, [6, 11], [[11, 12, 44], [6, 9, 12]]⟩,
  ⟨[(3, 9)], 1, [27, 28], [[27, 28, 31]]⟩,
  ⟨[(4, 9)], 2, [24, 26], [[24, 25, 28], [25, 26, 47]]⟩,
  ⟨[(3, 9), (6, 10)], 2, [10, 13], [[10, 11, 14], [13, 14, 16]]⟩,
  ⟨[(6, 9), (7, 10)], 2, [18, 22], [[18, 20, 23], [22, 23, 26]]⟩,
  ⟨[(0, 2), (2, 8), (3, 6), (4, 7), (5, 8), (6, 9), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 17, 1229235273, 2121, 521, 38052937, 1090633, 140361, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [24], [], [], [18], [], [], [], [8], [], [2], [], [2, 3], [], [], [2, 3, 7, 8, 9, 10, 11, 13, 14, 15], [], [10], [], [0], [], [], [0, 1], [], [4], [], [], [4, 6], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [18, 19], [15], [2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15], [2, 3, 7, 8, 9, 11, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22], [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21], [2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20], [23, 24], [4, 6, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25], [7, 8], [2, 3, 9], [2, 3, 7, 8, 9, 11], [0, 1, 5]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0131


open D0131
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0131
namespace Bench.D0168
namespace D0168
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 16), (1, 2), (1, 16), (1, 19), (2, 3), (2, 17), (2, 19), (3, 4), (3, 17), (4, 5), (4, 13), (4, 17), (5, 6), (5, 13), (6, 7), (6, 13), (6, 15), (7, 8), (7, 15), (8, 9), (8, 14), (8, 15), (9, 10), (9, 12), (9, 14), (9, 18), (10, 11), (10, 12), (11, 12), (11, 16), (12, 16), (12, 18), (13, 14), (13, 15), (13, 17), (14, 15), (14, 17), (14, 18), (16, 18), (16, 19), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[], 1, [30, 32], [[30, 31, 32]]⟩,
  ⟨[], 1, [33, 40], [[32, 33, 40]]⟩,
  ⟨[], 1, [41, 44], [[40, 41, 44]]⟩,
  ⟨[(0, 4)], 2, [0, 5], [[4, 5, 41], [0, 2, 4]]⟩,
  ⟨[], 1, [3, 8], [[3, 5, 8]]⟩,
  ⟨[(0, 4)], 2, [7, 42], [[42, 43, 44], [7, 8, 43]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 42]]⟩,
  ⟨[(2, 5)], 2, [25, 26], [[26, 27, 39], [25, 27, 33]]⟩,
  ⟨[(1, 6)], 2, [24, 28], [[24, 25, 29], [28, 29, 30]]⟩,
  ⟨[(2, 6)], 1, [34, 36], [[34, 36, 38]]⟩,
  ⟨[(4, 7)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(4, 7)], 2, [9, 12], [[12, 13, 36], [9, 10, 13]]⟩,
  ⟨[(6, 8)], 1, [35, 37], [[34, 35, 37]]⟩,
  ⟨[(1, 8)], 2, [21, 23], [[21, 22, 26], [22, 23, 37]]⟩,
  ⟨[], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[(1, 9)], 2, [16, 17], [[16, 18, 20], [17, 18, 35]]⟩,
  ⟨[(6, 9)], 2, [11, 14], [[14, 15, 17], [11, 12, 15]]⟩,
  ⟨[(0, 3), (1, 3), (2, 4), (3, 7), (4, 9), (5, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[36260425, 4681, 4803145, 281161, 4, 137, 136923721, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [21], [], [], [], [19], [], [10], [], [], [9, 10], [], [1], [], [0, 1], [], [], [2], [], [], [2, 4], [], [], [5], [], [], [12], [12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [15], [0, 1, 2, 3, 4, 6, 7], [0, 1, 3], [8, 9, 10], [2, 4, 6], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11], [5, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 17, 18, 19, 20, 21, 22], [20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16], [18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 17, 18, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0168


open D0168
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0168
namespace Bench.D0800
namespace D0800
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 15), (1, 17), (2, 3), (2, 15), (3, 4), (3, 13), (3, 15), (4, 5), (4, 13), (5, 6), (5, 13), (5, 14), (6, 7), (6, 14), (7, 8), (7, 12), (7, 14), (8, 9), (8, 12), (8, 16), (9, 10), (9, 16), (9, 18), (10, 11), (10, 18), (11, 17), (11, 18), (11, 19), (12, 13), (12, 14), (12, 16), (13, 14), (13, 15), (13, 16), (15, 16), (15, 17), (15, 19), (16, 18), (16, 19), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [25, 26, 41], [[25, 26, 41]]⟩,
  ⟨[(0, 2)], 1, [21, 23], [[21, 23, 25]]⟩,
  ⟨[], 1, [22, 34], [[22, 23, 34]]⟩,
  ⟨[(0, 4)], 1, [42, 44], [[41, 42, 44]]⟩,
  ⟨[(0, 5)], 1, [32, 37], [[32, 34, 37]]⟩,
  ⟨[(4, 5)], 2, [36, 40], [[36, 37, 38], [38, 40, 42]]⟩,
  ⟨[(0, 6)], 1, [30, 31], [[30, 31, 44]]⟩,
  ⟨[(1, 7)], 2, [24, 27], [[27, 28, 30], [24, 26, 28]]⟩,
  ⟨[(0, 6), (1, 7)], 2, [29, 39], [[29, 31, 43], [39, 40, 43]]⟩,
  ⟨[(6, 7)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[], 2, [0, 4], [[4, 5, 39], [0, 2, 5]]⟩,
  ⟨[(3, 7)], 1, [18, 19], [[18, 19, 22]]⟩,
  ⟨[(4, 7)], 2, [20, 35], [[19, 20, 33], [32, 33, 35]]⟩,
  ⟨[(7, 8)], 1, [16, 17], [[16, 17, 20]]⟩,
  ⟨[(7, 8)], 2, [13, 14], [[14, 15, 35], [13, 15, 17]]⟩,
  ⟨[], 1, [11, 12], [[11, 12, 14]]⟩,
  ⟨[(5, 9)], 2, [8, 10], [[8, 9, 12], [9, 10, 36]]⟩,
  ⟨[(3, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(0, 6), (1, 9), (2, 10), (4, 5), (5, 8), (6, 7), (7, 8), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[600393, 585, 35145, 17, 8726857, 4, 69544265, 2300913993],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [12], [], [0], [], [], [0, 1], [], [2], [], [2, 4], [], [], [6], [], [], [6, 7], [], [10], [], [], [24], [], [], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [16, 17], [], [2, 4, 5, 6, 7, 8, 9], [6, 7, 8], [10, 23], [2, 4, 5], [0, 1, 3], [2, 4, 5, 6, 7, 8, 9, 10, 21, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19, 21, 23], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [24, 25], [16, 17, 18, 22, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [16, 17, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0800


open D0800
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0800
namespace Bench.D1785
namespace D1785
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 13), (1, 16), (1, 19), (2, 3), (2, 13), (3, 4), (3, 13), (3, 14), (4, 5), (4, 14), (5, 6), (5, 12), (5, 14), (5, 17), (6, 7), (6, 12), (7, 8), (7, 12), (7, 15), (8, 9), (8, 15), (9, 10), (9, 15), (9, 18), (10, 11), (10, 18), (11, 18), (11, 19), (12, 15), (12, 17), (13, 14), (13, 16), (14, 16), (14, 17), (14, 18), (15, 17), (15, 18), (16, 18), (16, 19), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 31], [[1, 2, 31]]⟩,
  ⟨[(0, 1)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[(0, 2)], 1, [30, 44], [[30, 31, 44]]⟩,
  ⟨[(0, 2)], 2, [5, 41], [[41, 42, 44], [5, 6, 42]]⟩,
  ⟨[(2, 3)], 1, [4, 35], [[4, 5, 35]]⟩,
  ⟨[(2, 3)], 2, [34, 38], [[36, 38, 41], [34, 35, 36]]⟩,
  ⟨[], 1, [37, 43], [[37, 38, 43]]⟩,
  ⟨[(4, 5)], 1, [16, 17], [[16, 17, 37]]⟩,
  ⟨[(5, 6)], 1, [12, 13], [[12, 13, 16]]⟩,
  ⟨[(3, 6)], 2, [9, 10], [[9, 11, 13], [10, 11, 34]]⟩,
  ⟨[(4, 7)], 1, [39, 40], [[39, 40, 43]]⟩,
  ⟨[(5, 8)], 2, [15, 32], [[15, 17, 33], [32, 33, 39]]⟩,
  ⟨[(7, 8)], 1, [14, 19], [[14, 15, 19]]⟩,
  ⟨[(7, 8)], 2, [18, 22], [[21, 22, 32], [18, 19, 21]]⟩,
  ⟨[(2, 8), (4, 9)], 2, [3, 7], [[3, 4, 8], [7, 8, 10]]⟩,
  ⟨[(4, 9)], 1, [20, 24], [[20, 22, 24]]⟩,
  ⟨[(5, 9)], 2, [23, 27], [[23, 24, 26], [26, 27, 40]]⟩,
  ⟨[(0, 9)], 2, [25, 28], [[25, 27, 29], [28, 29, 30]]⟩,
  ⟨[(0, 1), (1, 8), (2, 4), (3, 6), (4, 6), (5, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37513, 17, 2185, 4477577, 33, 135817, 143938185, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [], [24], [], [5], [], [5, 6], [], [], [13], [], [], [13, 15], [], [], [9], [], [8, 9], [], [], [4], [], [2, 4], [], [], [0], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [7, 8, 9], [10], [5, 6, 14], [20], [5, 6, 14, 19, 20], [13, 15, 16], [2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17], [7, 8, 9, 10, 11], [2, 3, 4], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [22, 24], [2, 3, 4, 7, 8, 9, 10, 11, 12], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1785


open D1785
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1785
namespace Bench.D1790
namespace D1790
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 12), (1, 13), (1, 19), (2, 3), (2, 13), (3, 4), (3, 13), (3, 16), (4, 5), (4, 16), (4, 17), (5, 6), (5, 17), (6, 7), (6, 14), (6, 17), (7, 8), (7, 14), (8, 9), (8, 14), (8, 18), (9, 10), (9, 15), (9, 18), (10, 11), (10, 15), (11, 15), (11, 19), (12, 13), (12, 15), (12, 16), (12, 17), (12, 19), (13, 16), (14, 17), (14, 18), (15, 17), (15, 18), (15, 19), (16, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [10, 11, 37], [[10, 11, 37]]⟩,
  ⟨[], 1, [32, 34], [[32, 34, 37]]⟩,
  ⟨[(0, 3)], 1, [7, 8], [[7, 8, 10]]⟩,
  ⟨[(2, 3)], 2, [3, 4], [[4, 5, 32], [3, 5, 8]]⟩,
  ⟨[], 1, [6, 36], [[4, 6, 36]]⟩,
  ⟨[(4, 5)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(4, 5)], 2, [30, 33], [[30, 31, 42], [33, 36, 42]]⟩,
  ⟨[(0, 5)], 2, [40, 43], [[33, 35, 40], [34, 35, 43]]⟩,
  ⟨[(1, 5)], 2, [9, 14], [[9, 11, 13], [13, 14, 43]]⟩,
  ⟨[(0, 6)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[(1, 7)], 1, [41, 44], [[40, 41, 44]]⟩,
  ⟨[(1, 8)], 2, [25, 27], [[25, 26, 29], [26, 27, 41]]⟩,
  ⟨[(1, 8)], 1, [38, 39], [[38, 39, 44]]⟩,
  ⟨[(1, 8)], 2, [22, 23], [[23, 24, 39], [22, 24, 27]]⟩,
  ⟨[(1, 9)], 1, [18, 19], [[18, 19, 38]]⟩,
  ⟨[(0, 9)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(0, 9), (1, 10)], 2, [17, 20], [[17, 18, 21], [20, 21, 23]]⟩,
  ⟨[(0, 4), (1, 3), (3, 5), (6, 9), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 33, 299657, 72520329, 2185, 17033, 17994377, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [], [19], [], [22], [], [22, 23], [], [], [12], [], [], [2], [], [], [2, 3], [], [0], [], [0, 1], [], [], [], [6], [], [8], [8, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25], [21], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 21, 22, 23, 24, 25], [21, 22, 23, 24, 25], [12, 13, 15, 21, 22, 23, 24, 25], [19, 20], [22, 23, 25], [2, 3, 4], [0, 1, 5], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10], [6, 9], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25], [12, 13], [0, 1, 2, 3, 4, 5, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1790


open D1790
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1790
namespace Bench.D1806
namespace D1806
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 13), (1, 19), (2, 3), (2, 13), (3, 4), (3, 13), (3, 14), (4, 5), (4, 14), (4, 18), (5, 6), (5, 18), (5, 20), (6, 7), (6, 20), (7, 8), (7, 12), (7, 15), (7, 20), (8, 9), (8, 12), (9, 10), (9, 12), (9, 16), (10, 11), (10, 16), (11, 16), (11, 17), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 17), (13, 19), (14, 15), (14, 18), (15, 18), (15, 20), (16, 17), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [36, 37, 45], [[36, 37, 45]]⟩,
  ⟨[(1, 2)], 1, [33, 39], [[33, 37, 39]]⟩,
  ⟨[(1, 3)], 1, [30, 31], [[30, 31, 45]]⟩,
  ⟨[(1, 3)], 2, [32, 40], [[31, 32, 46], [39, 40, 46]]⟩,
  ⟨[(2, 4)], 1, [34, 38], [[33, 34, 38]]⟩,
  ⟨[(4, 5)], 1, [35, 41], [[34, 35, 41]]⟩,
  ⟨[], 1, [42, 43], [[41, 42, 43]]⟩,
  ⟨[(6, 7)], 1, [12, 13], [[12, 13, 42]]⟩,
  ⟨[(4, 8)], 2, [8, 9], [[8, 10, 12], [9, 10, 38]]⟩,
  ⟨[(4, 8)], 1, [11, 15], [[11, 13, 15]]⟩,
  ⟨[(6, 8)], 2, [16, 44], [[15, 16, 47], [43, 44, 47]]⟩,
  ⟨[(5, 8)], 2, [20, 22], [[21, 22, 44], [20, 21, 35]]⟩,
  ⟨[(3, 9)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(2, 8)], 2, [0, 4], [[4, 5, 40], [0, 2, 5]]⟩,
  ⟨[(4, 8)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(3, 8), (5, 9)], 2, [14, 17], [[14, 16, 18], [17, 18, 22]]⟩,
  ⟨[(0, 9)], 1, [26, 27], [[26, 27, 36]]⟩,
  ⟨[(1, 9)], 2, [25, 28], [[25, 27, 29], [28, 29, 30]]⟩,
  ⟨[(1, 9), (2, 10)], 2, [19, 23], [[23, 24, 26], [19, 20, 24]]⟩,
  ⟨[(0, 4), (1, 3), (2, 5), (3, 7), (4, 6), (5, 8), (7, 9), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1198409, 17, 1097, 2246985, 143280457, 2458536265, 8521, 4, 67913],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [10], [], [8], [], [7, 8], [], [], [17], [], [], [16], [], [], [5], [], [], [], [5, 6], [], [1], [], [0, 1], [], [], [2], [2, 3], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [5, 6, 12, 13, 14, 15, 16, 17, 19, 20, 21], [13], [0, 1, 4], [0, 1, 2, 3, 4, 25, 27], [7, 8, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27], [9, 10], [5, 6, 12, 14, 15, 16, 17, 19, 20], [17, 19], [5, 6, 12, 14, 15, 16], [5, 6, 12], [2, 3, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27], [14, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1806


open D1806
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1806
noncomputable def D0026seed1_0 := weave 18 Bench.D0026.init Bench.D0027.init
noncomputable def D0026seed1_1 := weave 18 Bench.D0131.init Bench.D0168.init
noncomputable def D0026seed1_2 := weave 18 Bench.D0800.init Bench.D1785.init
noncomputable def D0026seed1_3 := weave 18 Bench.D1790.init Bench.D1806.init
noncomputable def D0026seed2_0 := weave 19 D0026seed1_0 D0026seed1_1
noncomputable def D0026seed2_1 := weave 19 D0026seed1_2 D0026seed1_3
noncomputable def D0026seed3_0 := weave 20 D0026seed2_0 D0026seed2_1
theorem D0026v0 : Verified Wide12x3.dims Wide12x3.wires D0026seed3_0 0 D0026seed3_0 := start _ _ _
theorem D0026ck13 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 13 D0026seed3_0 = true := by decide +kernel
theorem D0026v13 : Verified Wide12x3.dims Wide12x3.wires D0026seed3_0 13 (validMask Wide12x3.dims) := chunk_verified (n:=13) Wide12x3.good Wide12x3.perm D0026v0 D0026ck13
theorem D0026split3_0 : Full Wide12x2.dims Wide12x2.wires D0026seed2_0 13 ∧ Full Wide12x2.dims Wide12x2.wires D0026seed2_1 13 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0026v13
theorem D0026split2_0 : Full Wide12x1.dims Wide12x1.wires D0026seed1_0 13 ∧ Full Wide12x1.dims Wide12x1.wires D0026seed1_1 13 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0026split3_0.1
theorem D0026split2_1 : Full Wide12x1.dims Wide12x1.wires D0026seed1_2 13 ∧ Full Wide12x1.dims Wide12x1.wires D0026seed1_3 13 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0026split3_0.2
theorem D0026split1_0 : Full gs net Bench.D0026.init 13 ∧ Full gs net Bench.D0027.init 13 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0026split2_0.1
theorem D0026split1_1 : Full gs net Bench.D0131.init 13 ∧ Full gs net Bench.D0168.init 13 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0026split2_0.2
theorem D0026split1_2 : Full gs net Bench.D0800.init 13 ∧ Full gs net Bench.D1785.init 13 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0026split2_1.1
theorem D0026split1_3 : Full gs net Bench.D1790.init 13 ∧ Full gs net Bench.D1806.init 13 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0026split2_1.2
theorem Bench.D0026.result : Certified Bench.D0026.D0026.patch 13 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0026.program_ok routing D0026split1_0.1
#print axioms Bench.D0026.result
theorem Bench.D0027.result : Certified Bench.D0027.D0027.patch 13 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0027.program_ok routing D0026split1_0.2
#print axioms Bench.D0027.result
theorem Bench.D0131.result : Certified Bench.D0131.D0131.patch 13 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0131.program_ok routing D0026split1_1.1
#print axioms Bench.D0131.result
theorem Bench.D0168.result : Certified Bench.D0168.D0168.patch 13 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0168.program_ok routing D0026split1_1.2
#print axioms Bench.D0168.result
theorem Bench.D0800.result : Certified Bench.D0800.D0800.patch 13 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0800.program_ok routing D0026split1_2.1
#print axioms Bench.D0800.result
theorem Bench.D1785.result : Certified Bench.D1785.D1785.patch 13 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1785.program_ok routing D0026split1_2.2
#print axioms Bench.D1785.result
theorem Bench.D1790.result : Certified Bench.D1790.D1790.patch 13 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1790.program_ok routing D0026split1_3.1
#print axioms Bench.D1790.result
theorem Bench.D1806.result : Certified Bench.D1806.D1806.patch 13 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1806.program_ok routing D0026split1_3.2
#print axioms Bench.D1806.result
