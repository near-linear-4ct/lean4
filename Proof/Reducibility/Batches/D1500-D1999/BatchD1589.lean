import Wide11x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D1589
namespace D1589
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 12), (1, 15), (1, 17), (1, 18), (2, 3), (2, 15), (3, 4), (3, 13), (3, 15), (4, 5), (4, 11), (4, 13), (5, 6), (5, 11), (6, 7), (6, 11), (6, 14), (7, 8), (7, 14), (8, 9), (8, 14), (8, 16), (9, 10), (9, 16), (10, 16), (10, 18), (11, 13), (11, 14), (12, 13), (12, 14), (12, 15), (12, 17), (13, 14), (13, 15), (14, 16), (14, 17), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 6, 35], [[4, 6, 35]]⟩,
  ⟨[(1, 2)], 1, [7, 42], [[6, 7, 42]]⟩,
  ⟨[], 1, [40, 41], [[40, 41, 42]]⟩,
  ⟨[(1, 4)], 2, [33, 38], [[33, 35, 39], [38, 39, 40]]⟩,
  ⟨[(2, 4)], 1, [0, 2], [[0, 2, 7]]⟩,
  ⟨[], 1, [29], [[1, 2, 29]]⟩,
  ⟨[(1, 4)], 2, [28], [[28, 29, 41]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 28]]⟩,
  ⟨[(2, 4)], 2, [23, 24], [[24, 25, 38], [23, 25, 27]]⟩,
  ⟨[(0, 5)], 1, [5, 34], [[4, 5, 34]]⟩,
  ⟨[(3, 5)], 2, [36, 37], [[32, 34, 37], [32, 33, 36]]⟩,
  ⟨[(3, 6)], 1, [3, 9], [[3, 5, 9]]⟩,
  ⟨[(3, 6)], 2, [8, 11], [[11, 12, 37], [8, 9, 12]]⟩,
  ⟨[], 1, [10, 15], [[10, 11, 15]]⟩,
  ⟨[(5, 7)], 2, [14, 31], [[14, 15, 30], [30, 31, 36]]⟩,
  ⟨[(0, 8)], 1, [21, 22], [[21, 22, 24]]⟩,
  ⟨[(0, 8)], 2, [18, 19], [[18, 20, 22], [19, 20, 31]]⟩,
  ⟨[(7, 8)], 2, [13, 16], [[16, 17, 19], [13, 14, 17]]⟩,
  ⟨[(0, 1), (1, 3), (2, 6), (3, 5), (4, 8), (5, 9), (6, 7), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17673, 17, 2313, 1123593, 33, 35988745, 65, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [], [], [19], [], [10], [], [], [9, 10], [], [], [7], [], [1], [], [0, 1], [], [], [2], [], [2, 4], [], [], [15], [15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24], [5, 7], [0, 1, 3], [8, 9, 10, 11, 13], [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13], [13], [24], [0, 1, 3, 5, 6, 7], [8, 9, 10], [2, 4, 14], [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 21, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21, 22, 23, 24], [19, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1589


open D1589
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1589
namespace Bench.D1590
namespace D1590
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 11), (1, 18), (2, 3), (2, 11), (2, 12), (3, 4), (3, 12), (4, 5), (4, 12), (4, 17), (5, 6), (5, 17), (6, 7), (6, 14), (6, 16), (6, 17), (7, 8), (7, 13), (7, 14), (8, 9), (8, 13), (8, 15), (9, 10), (9, 15), (10, 15), (10, 18), (11, 12), (11, 13), (11, 14), (11, 15), (11, 16), (11, 18), (12, 16), (12, 17), (13, 14), (13, 15), (14, 16), (15, 18), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [31, 32, 38], [[31, 32, 38]]⟩,
  ⟨[(1, 2)], 1, [34, 40], [[32, 34, 40]]⟩,
  ⟨[(1, 3)], 1, [21, 22], [[21, 22, 38]]⟩,
  ⟨[(1, 3)], 2, [16, 18], [[16, 17, 22], [17, 18, 40]]⟩,
  ⟨[(0, 4)], 1, [33, 39], [[31, 33, 39]]⟩,
  ⟨[(1, 4)], 2, [20, 25], [[24, 25, 39], [20, 21, 24]]⟩,
  ⟨[(0, 5)], 1, [19, 42], [[18, 19, 42]]⟩,
  ⟨[(2, 5)], 2, [30, 37], [[36, 37, 42], [30, 34, 36]]⟩,
  ⟨[(1, 6)], 1, [35, 41], [[33, 35, 41]]⟩,
  ⟨[(0, 7)], 1, [23, 27], [[23, 25, 27]]⟩,
  ⟨[(0, 7)], 2, [26, 29], [[26, 27, 28], [28, 29, 41]]⟩,
  ⟨[], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(6, 7)], 2, [0, 4], [[0, 2, 5], [4, 5, 35]]⟩,
  ⟨[(5, 7)], 2, [3, 8], [[7, 8, 30], [3, 4, 7]]⟩,
  ⟨[(2, 8)], 1, [14, 15], [[14, 15, 19]]⟩,
  ⟨[(1, 8)], 2, [11, 12], [[12, 13, 37], [11, 13, 15]]⟩,
  ⟨[(2, 8)], 2, [6, 9], [[9, 10, 12], [6, 8, 10]]⟩,
  ⟨[(0, 5), (1, 7), (2, 8), (3, 9), (4, 8), (5, 7), (6, 9), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 265, 2181705, 150089, 34687561, 281161, 8777, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [7], [], [6], [], [], [1], [], [0, 1], [], [], [3], [], [], [], [3, 4], [], [], [20], [], [18], [], [], [12], [10, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [5, 6], [0, 1, 2, 3, 4, 5, 6, 14, 15, 16, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 14, 15, 16, 21, 23], [0, 1, 2, 3, 4, 5, 6, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 14, 15, 16], [7, 8], [0, 1, 2, 3, 4, 14, 16], [0, 1, 2], [20, 22], [17, 18], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [3, 4, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1590


open D1590
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1590
namespace Bench.D1591
namespace D1591
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 13), (2, 17), (3, 4), (3, 13), (4, 5), (4, 13), (4, 14), (5, 6), (5, 14), (6, 7), (6, 11), (6, 14), (7, 8), (7, 11), (8, 9), (8, 11), (8, 12), (8, 16), (9, 10), (9, 15), (9, 16), (10, 15), (10, 18), (11, 12), (11, 14), (12, 13), (12, 14), (12, 16), (13, 14), (13, 15), (13, 16), (13, 17), (15, 16), (15, 17), (15, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [23, 24, 34], [[23, 24, 34]]⟩,
  ⟨[], 1, [32, 37], [[32, 34, 37]]⟩,
  ⟨[(1, 3)], 1, [21, 27], [[21, 24, 27]]⟩,
  ⟨[(1, 3)], 2, [26, 36], [[26, 27, 39], [36, 37, 39]]⟩,
  ⟨[(0, 4)], 1, [22, 30], [[22, 23, 30]]⟩,
  ⟨[(2, 4)], 2, [31, 35], [[30, 31, 33], [32, 33, 35]]⟩,
  ⟨[(3, 5)], 1, [25, 28], [[25, 26, 28]]⟩,
  ⟨[], 1, [29, 41], [[28, 29, 41]]⟩,
  ⟨[(0, 6)], 2, [38, 42], [[36, 38, 40], [40, 41, 42]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 42]]⟩,
  ⟨[(6, 8)], 2, [3, 7], [[7, 8, 38], [3, 4, 8]]⟩,
  ⟨[(0, 8)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(6, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(4, 7)], 1, [17, 18], [[17, 18, 31]]⟩,
  ⟨[(2, 8)], 2, [16, 19], [[16, 17, 20], [19, 20, 22]]⟩,
  ⟨[(0, 8)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(3, 8)], 2, [9, 13], [[9, 10, 12], [12, 13, 35]]⟩,
  ⟨[(2, 8)], 2, [11, 14], [[14, 15, 18], [11, 13, 15]]⟩,
  ⟨[(0, 4), (1, 6), (2, 3), (4, 8), (5, 9), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[150089, 8997449, 137, 8777, 69814857, 17386057, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [8], [], [], [11], [], [4], [], [2, 4], [], [], [1], [], [], [0, 1], [], [5], [], [5, 6], [], [], [], [], [22], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [5, 6, 19], [0, 1, 7], [0, 1, 2, 3, 4, 5, 6, 7, 17, 18, 19], [0, 1, 5, 6, 7, 17, 19], [24], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 17, 18, 19, 23, 24], [10, 11], [20, 22], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24], [8, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1591


open D1591
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1591
namespace Bench.D1593
namespace D1593
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 15), (2, 16), (3, 4), (3, 15), (4, 5), (4, 11), (4, 13), (4, 15), (5, 6), (5, 11), (5, 12), (6, 7), (6, 12), (7, 8), (7, 12), (7, 17), (8, 9), (8, 14), (8, 17), (9, 10), (9, 14), (10, 14), (10, 18), (11, 12), (11, 13), (11, 14), (11, 17), (12, 17), (13, 14), (13, 15), (13, 16), (14, 16), (14, 17), (14, 18), (15, 16), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [12, 13, 31], [[12, 13, 31]]⟩,
  ⟨[(1, 2)], 1, [14, 36], [[13, 14, 36]]⟩,
  ⟨[(1, 3)], 1, [32, 35], [[31, 32, 35]]⟩,
  ⟨[(1, 3)], 2, [38, 41], [[35, 37, 38], [36, 37, 41]]⟩,
  ⟨[(3, 4)], 1, [40, 42], [[38, 40, 42]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 42]]⟩,
  ⟨[(3, 6)], 2, [3, 7], [[3, 4, 8], [7, 8, 41]]⟩,
  ⟨[(3, 6)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [29], [[1, 2, 29]]⟩,
  ⟨[(4, 6)], 2, [28], [[28, 29, 40]]⟩,
  ⟨[(2, 5), (3, 6)], 2, [6, 9], [[6, 7, 10], [9, 10, 14]]⟩,
  ⟨[(1, 6)], 1, [33, 39], [[32, 33, 39]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 39]]⟩,
  ⟨[], 1, [20, 22], [[20, 22, 25]]⟩,
  ⟨[(6, 8)], 2, [21, 30], [[21, 22, 34], [30, 33, 34]]⟩,
  ⟨[(3, 8), (7, 9)], 2, [23, 26], [[23, 24, 27], [26, 27, 28]]⟩,
  ⟨[(0, 8), (7, 9)], 2, [11, 17], [[16, 17, 30], [11, 12, 16]]⟩,
  ⟨[(3, 8)], 2, [15, 18], [[15, 17, 19], [18, 19, 21]]⟩,
  ⟨[(0, 4), (1, 2), (2, 5), (3, 5), (4, 5), (5, 8), (6, 9), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 133705, 8777, 18123337, 137, 17, 4491849, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [15], [], [], [16], [], [11], [], [], [], [11, 12], [], [3], [], [], [0], [], [0, 1], [], [], [], [8], [], [4], [4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [2, 3], [24], [0, 1, 2, 3, 6, 7, 8, 9, 10], [0, 1, 2, 3, 6, 7], [0, 1, 6], [0, 1, 2, 3, 6, 7, 8, 9, 10, 22, 24], [11, 12, 23], [11, 12, 16, 17, 21, 23], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 16, 17, 20, 21, 22, 23, 24], [8, 9], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [16, 17], [15, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1593


open D1593
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1593
namespace Bench.D1594
namespace D1594
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 12), (1, 13), (1, 18), (2, 3), (2, 11), (2, 12), (3, 4), (3, 11), (4, 5), (4, 11), (4, 15), (5, 6), (5, 15), (6, 7), (6, 15), (6, 17), (7, 8), (7, 17), (8, 9), (8, 14), (8, 16), (8, 17), (9, 10), (9, 16), (10, 16), (10, 18), (11, 12), (11, 15), (12, 13), (12, 15), (13, 14), (13, 15), (13, 16), (13, 18), (14, 15), (14, 16), (14, 17), (15, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[(0, 1)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[], 1, [5, 37], [[5, 6, 37]]⟩,
  ⟨[(0, 2)], 2, [28, 36], [[36, 37, 42], [28, 29, 42]]⟩,
  ⟨[(2, 3)], 1, [26, 27], [[26, 27, 28]]⟩,
  ⟨[], 1, [22, 24], [[22, 24, 27]]⟩,
  ⟨[(2, 4)], 2, [23, 34], [[34, 36, 39], [23, 24, 39]]⟩,
  ⟨[(4, 5)], 1, [25, 40], [[23, 25, 40]]⟩,
  ⟨[(4, 5)], 2, [35, 41], [[38, 40, 41], [34, 35, 38]]⟩,
  ⟨[(0, 6)], 2, [4, 33], [[4, 5, 32], [32, 33, 35]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 33]]⟩,
  ⟨[(5, 7)], 2, [3, 8], [[8, 9, 30], [3, 4, 9]]⟩,
  ⟨[(4, 7)], 1, [20, 21], [[20, 21, 25]]⟩,
  ⟨[(0, 7)], 2, [17, 18], [[17, 19, 21], [18, 19, 41]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 18]]⟩,
  ⟨[(5, 8)], 2, [12, 13], [[13, 14, 31], [12, 14, 16]]⟩,
  ⟨[(4, 8)], 2, [7, 10], [[7, 8, 11], [10, 11, 13]]⟩,
  ⟨[(0, 1), (1, 6), (2, 8), (3, 9), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[265, 17, 33, 9606281, 17545, 17994889, 562313, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [], [23], [], [], [9], [], [0], [], [0, 1], [], [], [3], [], [3, 4], [], [], [5], [], [], [], [5, 7], [], [18], [18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [8, 9], [0, 1, 2], [11], [0, 1, 2, 8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [22, 23], [3, 4, 5, 6, 7, 13, 15], [17], [5, 7, 15], [3, 4, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1594


open D1594
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1594
namespace Bench.D1595
namespace D1595
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 15), (1, 17), (2, 3), (2, 15), (3, 4), (3, 14), (3, 15), (4, 5), (4, 11), (4, 14), (5, 6), (5, 11), (6, 7), (6, 11), (6, 12), (7, 8), (7, 12), (7, 13), (8, 9), (8, 13), (8, 18), (9, 10), (9, 18), (10, 16), (10, 17), (10, 18), (11, 12), (11, 14), (12, 13), (12, 14), (13, 14), (13, 16), (13, 18), (14, 15), (14, 16), (14, 17), (15, 17), (16, 17), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [25, 26, 29], [[25, 26, 29]]⟩,
  ⟨[(1, 2)], 1, [22, 24], [[22, 24, 26]]⟩,
  ⟨[], 1, [23, 36], [[23, 24, 36]]⟩,
  ⟨[(1, 3)], 2, [27, 35], [[35, 36, 42], [27, 29, 42]]⟩,
  ⟨[], 1, [34, 38], [[34, 35, 38]]⟩,
  ⟨[(3, 4)], 2, [28, 39], [[38, 39, 41], [27, 28, 41]]⟩,
  ⟨[(4, 5)], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(4, 5)], 1, [37, 40], [[37, 39, 40]]⟩,
  ⟨[(4, 5)], 2, [0, 4], [[4, 5, 40], [0, 2, 5]]⟩,
  ⟨[(3, 6)], 1, [32, 33], [[32, 33, 34]]⟩,
  ⟨[(1, 7)], 2, [19, 20], [[20, 21, 32], [19, 21, 23]]⟩,
  ⟨[(3, 7)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(4, 7)], 2, [6, 9], [[9, 10, 37], [6, 7, 10]]⟩,
  ⟨[(3, 8)], 1, [16, 18], [[16, 18, 20]]⟩,
  ⟨[(1, 8)], 2, [17, 31], [[30, 31, 33], [17, 18, 30]]⟩,
  ⟨[(3, 8)], 2, [8, 12], [[12, 13, 31], [8, 9, 13]]⟩,
  ⟨[(3, 8)], 2, [11, 14], [[11, 12, 15], [14, 15, 17]]⟩,
  ⟨[(0, 5), (1, 4), (2, 7), (4, 8), (5, 9), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4425, 280905, 2181449, 585, 17, 172575049, 4, 17385801],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [14], [], [9], [], [], [8, 9], [], [], [3], [], [0], [], [0, 1], [], [], [6], [], [], [11], [], [], [23], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24], [23, 24], [0, 1, 5], [2, 3], [6, 10], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5, 6, 10, 12], [11, 20, 21, 22, 23, 24], [11, 22], [7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 19, 20, 21, 22, 23, 24], [7, 8, 9, 13, 14, 15], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24], [21, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1595


open D1595
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1595
namespace Bench.D1598
namespace D1598
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 14), (1, 2), (1, 14), (1, 18), (2, 3), (2, 15), (2, 18), (3, 4), (3, 15), (3, 16), (4, 5), (4, 16), (5, 6), (5, 16), (5, 17), (6, 7), (6, 12), (6, 17), (7, 8), (7, 11), (7, 12), (8, 9), (8, 11), (9, 10), (9, 11), (9, 13), (10, 13), (10, 14), (11, 12), (11, 13), (12, 13), (12, 14), (12, 15), (12, 17), (12, 18), (13, 14), (14, 18), (15, 16), (15, 17), (15, 18), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [39, 40, 42], [[39, 40, 42]]⟩,
  ⟨[(0, 2)], 1, [10, 11], [[10, 11, 39]]⟩,
  ⟨[(0, 3)], 1, [15, 16], [[15, 16, 42]]⟩,
  ⟨[(0, 4)], 2, [9, 12], [[12, 13, 15], [9, 11, 13]]⟩,
  ⟨[(1, 4)], 1, [34, 35], [[34, 35, 40]]⟩,
  ⟨[(0, 4)], 2, [14, 18], [[18, 19, 35], [14, 16, 19]]⟩,
  ⟨[(0, 5)], 1, [36, 41], [[34, 36, 41]]⟩,
  ⟨[(2, 5)], 2, [6, 8], [[6, 7, 10], [7, 8, 41]]⟩,
  ⟨[(2, 6)], 1, [33, 38], [[33, 36, 38]]⟩,
  ⟨[(2, 6)], 2, [3, 4], [[3, 5, 8], [4, 5, 38]]⟩,
  ⟨[(2, 7)], 1, [32, 37], [[32, 33, 37]]⟩,
  ⟨[], 1, [28, 29], [[28, 29, 37]]⟩,
  ⟨[], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(2, 8)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(7, 8)], 1, [30, 31], [[30, 31, 32]]⟩,
  ⟨[(0, 9)], 2, [17, 21], [[17, 18, 22], [21, 22, 30]]⟩,
  ⟨[(0, 8), (2, 9)], 2, [25, 26], [[25, 27, 28], [26, 27, 31]]⟩,
  ⟨[(2, 8)], 2, [20, 23], [[23, 24, 26], [20, 21, 24]]⟩,
  ⟨[(0, 7), (1, 6), (2, 5), (4, 6), (5, 6), (6, 7), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2249289, 283209, 143807049, 4, 137, 2121, 70217, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [7], [], [], [], [11], [], [14], [], [], [21], [], [20, 21], [], [], [], [18], [], [], [4], [], [1], [], [0, 1], [], [2], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [4, 5], [0, 1, 3], [0, 1, 3, 4, 5, 6], [7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [14, 17, 18, 19, 20, 21, 22, 23, 24], [17, 18], [11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [7, 12], [14, 23], [14, 20, 21, 22, 23, 24], [11, 15], [20, 21, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1598


open D1598
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1598
namespace Bench.D1599
namespace D1599
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 16), (1, 2), (1, 13), (1, 16), (2, 3), (2, 13), (3, 4), (3, 13), (3, 17), (4, 5), (4, 17), (5, 6), (5, 12), (5, 17), (6, 7), (6, 11), (6, 12), (6, 15), (7, 8), (7, 15), (8, 9), (8, 15), (8, 18), (9, 10), (9, 18), (10, 14), (10, 16), (10, 18), (11, 12), (11, 13), (11, 14), (11, 15), (12, 13), (12, 17), (13, 14), (13, 16), (13, 17), (14, 15), (14, 16), (14, 18), (15, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [16, 19, 21], [[16, 19, 21]]⟩,
  ⟨[], 1, [20, 23], [[20, 21, 23]]⟩,
  ⟨[(1, 3)], 1, [17, 33], [[17, 19, 33]]⟩,
  ⟨[], 1, [32, 39], [[32, 33, 39]]⟩,
  ⟨[(1, 4)], 2, [24, 41], [[39, 41, 42], [23, 24, 42]]⟩,
  ⟨[], 1, [27, 29], [[27, 29, 41]]⟩,
  ⟨[(5, 6)], 1, [28, 40], [[27, 28, 40]]⟩,
  ⟨[(1, 6)], 2, [31, 37], [[36, 37, 40], [31, 32, 36]]⟩,
  ⟨[(3, 7)], 2, [18, 34], [[30, 31, 34], [17, 18, 30]]⟩,
  ⟨[(4, 6), (5, 7)], 2, [22, 25], [[25, 26, 29], [22, 24, 26]]⟩,
  ⟨[(1, 7)], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(3, 6)], 2, [0, 4], [[4, 5, 37], [0, 2, 5]]⟩,
  ⟨[(5, 7)], 1, [35, 38], [[34, 35, 38]]⟩,
  ⟨[(5, 8)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(5, 8)], 2, [6, 10], [[9, 10, 38], [6, 7, 9]]⟩,
  ⟨[(4, 8), (7, 9)], 2, [13, 15], [[14, 15, 35], [13, 14, 18]]⟩,
  ⟨[(7, 8)], 2, [8, 11], [[11, 12, 15], [8, 10, 12]]⟩,
  ⟨[(0, 6), (1, 5), (2, 4), (3, 8), (4, 9), (5, 7), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[141641, 18761, 17, 173091145, 534857, 4, 1097, 17901897],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [9], [], [6], [], [5, 6], [], [], [1], [], [], [0, 1], [], [], [3], [], [], [24], [], [23, 24], [], [], [12], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [11, 12], [3, 14], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14], [11, 12, 18, 19, 20, 21, 22, 23, 24], [22], [0, 1, 2, 4, 5, 6, 7], [0, 1, 2], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24], [8, 9], [4, 5, 6], [11, 12, 18, 19, 20, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], [11, 12, 18], [20, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1599


open D1599
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1599
noncomputable def D1589seed1_0 := weave 16 Bench.D1589.init Bench.D1590.init
noncomputable def D1589seed1_1 := weave 16 Bench.D1591.init Bench.D1593.init
noncomputable def D1589seed1_2 := weave 16 Bench.D1594.init Bench.D1595.init
noncomputable def D1589seed1_3 := weave 16 Bench.D1598.init Bench.D1599.init
noncomputable def D1589seed2_0 := weave 17 D1589seed1_0 D1589seed1_1
noncomputable def D1589seed2_1 := weave 17 D1589seed1_2 D1589seed1_3
noncomputable def D1589seed3_0 := weave 18 D1589seed2_0 D1589seed2_1
theorem D1589v0 : Verified Wide11x3.dims Wide11x3.wires D1589seed3_0 0 D1589seed3_0 := start _ _ _
theorem D1589ck7 : checkChunk Wide11x3.dims Wide11x3.wires (validMask Wide11x3.dims) 7 D1589seed3_0 = true := by decide +kernel
theorem D1589v7 : Verified Wide11x3.dims Wide11x3.wires D1589seed3_0 7 (validMask Wide11x3.dims) := chunk_verified (n:=7) Wide11x3.good Wide11x3.perm D1589v0 D1589ck7
theorem D1589split3_0 : Full Wide11x2.dims Wide11x2.wires D1589seed2_0 7 ∧ Full Wide11x2.dims Wide11x2.wires D1589seed2_1 7 :=
  split_batch (n:=18) Wide11x2.good Wide11x3.good Wide11x3.mapped rfl D1589v7
theorem D1589split2_0 : Full Wide11x1.dims Wide11x1.wires D1589seed1_0 7 ∧ Full Wide11x1.dims Wide11x1.wires D1589seed1_1 7 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D1589split3_0.1
theorem D1589split2_1 : Full Wide11x1.dims Wide11x1.wires D1589seed1_2 7 ∧ Full Wide11x1.dims Wide11x1.wires D1589seed1_3 7 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D1589split3_0.2
theorem D1589split1_0 : Full gs net Bench.D1589.init 7 ∧ Full gs net Bench.D1590.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D1589split2_0.1
theorem D1589split1_1 : Full gs net Bench.D1591.init 7 ∧ Full gs net Bench.D1593.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D1589split2_0.2
theorem D1589split1_2 : Full gs net Bench.D1594.init 7 ∧ Full gs net Bench.D1595.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D1589split2_1.1
theorem D1589split1_3 : Full gs net Bench.D1598.init 7 ∧ Full gs net Bench.D1599.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D1589split2_1.2
theorem Bench.D1589.result : Certified Bench.D1589.D1589.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1589.program_ok routing D1589split1_0.1
#print axioms Bench.D1589.result
theorem Bench.D1590.result : Certified Bench.D1590.D1590.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1590.program_ok routing D1589split1_0.2
#print axioms Bench.D1590.result
theorem Bench.D1591.result : Certified Bench.D1591.D1591.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1591.program_ok routing D1589split1_1.1
#print axioms Bench.D1591.result
theorem Bench.D1593.result : Certified Bench.D1593.D1593.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1593.program_ok routing D1589split1_1.2
#print axioms Bench.D1593.result
theorem Bench.D1594.result : Certified Bench.D1594.D1594.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1594.program_ok routing D1589split1_2.1
#print axioms Bench.D1594.result
theorem Bench.D1595.result : Certified Bench.D1595.D1595.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1595.program_ok routing D1589split1_2.2
#print axioms Bench.D1595.result
theorem Bench.D1598.result : Certified Bench.D1598.D1598.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1598.program_ok routing D1589split1_3.1
#print axioms Bench.D1598.result
theorem Bench.D1599.result : Certified Bench.D1599.D1599.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1599.program_ok routing D1589split1_3.2
#print axioms Bench.D1599.result
