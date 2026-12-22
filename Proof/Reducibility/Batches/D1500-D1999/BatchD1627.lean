import Wide11x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D1627
namespace D1627
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 11), (1, 18), (2, 3), (2, 11), (2, 16), (3, 4), (3, 13), (3, 16), (4, 5), (4, 12), (4, 13), (5, 6), (5, 12), (6, 7), (6, 12), (6, 15), (7, 8), (7, 15), (8, 9), (8, 15), (8, 17), (9, 10), (9, 17), (10, 17), (10, 18), (11, 16), (11, 17), (11, 18), (12, 13), (12, 14), (12, 15), (13, 14), (13, 16), (14, 15), (14, 16), (14, 17), (15, 17), (16, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 28], [[1, 2, 28]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 31], [[4, 5, 31]]⟩,
  ⟨[(0, 2)], 2, [27, 30], [[30, 31, 42], [27, 28, 42]]⟩,
  ⟨[], 1, [29, 41], [[29, 30, 41]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 41]]⟩,
  ⟨[(4, 5)], 1, [35, 36], [[35, 36, 38]]⟩,
  ⟨[], 1, [10, 11], [[10, 11, 36]]⟩,
  ⟨[(3, 6)], 2, [6, 7], [[7, 8, 29], [6, 8, 11]]⟩,
  ⟨[(4, 7)], 1, [37, 40], [[37, 39, 40]]⟩,
  ⟨[(5, 8)], 2, [32, 34], [[33, 34, 37], [32, 33, 35]]⟩,
  ⟨[(0, 7), (4, 8)], 2, [3], [[3, 4, 7]]⟩,
  ⟨[(0, 6), (3, 7)], 2, [9, 13], [[13, 14, 32], [9, 10, 14]]⟩,
  ⟨[(5, 7)], 1, [23, 24], [[23, 24, 40]]⟩,
  ⟨[(2, 7)], 2, [22, 25], [[25, 26, 27], [22, 24, 26]]⟩,
  ⟨[(4, 8)], 1, [18, 19], [[18, 19, 34]]⟩,
  ⟨[(5, 9)], 2, [12, 15], [[15, 16, 18], [12, 13, 16]]⟩,
  ⟨[(2, 8), (5, 9)], 2, [17, 20], [[17, 19, 21], [20, 21, 23]]⟩,
  ⟨[(0, 1), (1, 3), (2, 3), (3, 6), (4, 6), (6, 8), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 8777, 1097, 8589943369, 561737, 265, 17994313, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [23], [], [10], [], [], [], [15], [], [], [9], [], [3], [], [2, 3], [], [], [0], [], [0, 1], [], [], [6], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [10, 14], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [22, 23], [8, 9], [], [2, 3, 4], [8, 9, 12], [15, 16], [2, 3, 4, 11], [8, 9, 12, 15, 16, 17], [0, 1, 2, 3, 4, 7, 11, 13], [0, 1, 7], [0, 1, 2, 3, 4, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1627


open D1627
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1627
namespace Bench.D1628
namespace D1628
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 16), (2, 17), (3, 4), (3, 14), (3, 16), (4, 5), (4, 14), (5, 6), (5, 13), (5, 14), (6, 7), (6, 13), (7, 8), (7, 11), (7, 13), (8, 9), (8, 11), (8, 15), (9, 10), (9, 15), (10, 15), (10, 18), (11, 12), (11, 13), (11, 15), (12, 13), (12, 14), (12, 15), (12, 16), (13, 14), (14, 16), (15, 16), (15, 17), (15, 18), (16, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [29, 31, 34], [[29, 31, 34]]⟩,
  ⟨[(0, 2)], 1, [30, 32], [[29, 30, 32]]⟩,
  ⟨[(0, 3)], 1, [35, 38], [[34, 35, 38]]⟩,
  ⟨[(0, 4)], 2, [36, 37], [[33, 35, 37], [32, 33, 36]]⟩,
  ⟨[(0, 4)], 1, [39, 41], [[38, 39, 41]]⟩,
  ⟨[(4, 5)], 1, [40, 42], [[39, 40, 42]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 42]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [28], [[1, 2, 28]]⟩,
  ⟨[(5, 7)], 2, [27], [[27, 28, 40]]⟩,
  ⟨[(4, 7)], 2, [3, 7], [[3, 4, 8], [7, 8, 41]]⟩,
  ⟨[(0, 6)], 2, [6, 10], [[10, 11, 37], [6, 7, 11]]⟩,
  ⟨[(1, 7)], 1, [23, 24], [[23, 24, 31]]⟩,
  ⟨[(4, 7)], 2, [22, 25], [[22, 24, 26], [25, 26, 27]]⟩,
  ⟨[(2, 7), (4, 8)], 2, [19, 21], [[20, 21, 30], [19, 20, 23]]⟩,
  ⟨[(1, 8)], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[(3, 8)], 2, [12, 15], [[12, 13, 16], [15, 16, 36]]⟩,
  ⟨[(1, 8)], 2, [14, 17], [[14, 15, 18], [17, 18, 21]]⟩,
  ⟨[(0, 5), (1, 5), (2, 6), (4, 5), (5, 8), (6, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1200713, 538071625, 37449, 1097, 17453641, 137, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [16], [], [], [12], [], [], [11], [], [4], [], [], [2, 4], [], [0], [], [], [0, 1], [], [6], [], [], [7], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [0, 1, 5], [6, 9], [0, 1, 5, 23], [0, 1, 2, 3, 4, 5, 21, 23], [6, 9, 24], [0, 1, 2, 3, 4, 5, 10, 11, 20, 21, 23], [2, 3, 4], [10, 11], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24], [12, 13], [16, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1628


open D1628
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1628
namespace Bench.D1651
namespace D1651
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 11), (2, 18), (3, 4), (3, 11), (4, 5), (4, 11), (4, 15), (5, 6), (5, 12), (5, 15), (6, 7), (6, 12), (6, 14), (7, 8), (7, 14), (8, 9), (8, 14), (8, 17), (9, 10), (9, 16), (9, 17), (10, 16), (10, 19), (11, 13), (11, 15), (11, 16), (11, 17), (11, 18), (12, 13), (12, 14), (12, 15), (13, 14), (13, 15), (13, 17), (14, 17), (16, 17), (16, 18), (16, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [18, 19, 36], [[18, 19, 36]]⟩,
  ⟨[(0, 2)], 1, [14, 15], [[14, 15, 18]]⟩,
  ⟨[(0, 3)], 1, [35, 38], [[35, 36, 38]]⟩,
  ⟨[(0, 4)], 2, [16, 39], [[15, 16, 37], [35, 37, 39]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 39]]⟩,
  ⟨[(0, 5)], 2, [33, 41], [[30, 33, 40], [38, 40, 41]]⟩,
  ⟨[(4, 5)], 1, [32, 42], [[32, 33, 42]]⟩,
  ⟨[(4, 6)], 1, [23, 24], [[23, 24, 41]]⟩,
  ⟨[(4, 6)], 2, [22, 26], [[22, 24, 27], [26, 27, 42]]⟩,
  ⟨[(0, 6), (3, 7)], 2, [11, 12], [[11, 13, 16], [12, 13, 31]]⟩,
  ⟨[(3, 7)], 1, [25, 28], [[25, 26, 28]]⟩,
  ⟨[], 1, [29, 44], [[28, 29, 44]]⟩,
  ⟨[(5, 8)], 2, [34, 45], [[32, 34, 43], [43, 44, 45]]⟩,
  ⟨[(5, 9)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(5, 8)], 2, [0, 4], [[4, 5, 45], [0, 2, 5]]⟩,
  ⟨[(1, 8), (4, 9)], 2, [17, 20], [[17, 19, 21], [20, 21, 23]]⟩,
  ⟨[(4, 8), (5, 9)], 2, [3, 7], [[3, 4, 8], [7, 8, 34]]⟩,
  ⟨[(3, 8)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(0, 1), (1, 3), (2, 8), (3, 9), (4, 6), (5, 8), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 35401, 1073741961, 543305, 8777, 72501833, 17975881, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [7], [], [], [2], [], [1], [], [0, 1], [], [], [], [13], [], [25], [], [], [4], [], [4, 5], [], [], [], [15], [12], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [0, 1, 14], [0, 1, 4, 5, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 4, 5, 13, 14, 17, 19, 20, 21, 22, 23, 24, 25, 26], [2, 3], [0, 1, 13, 14, 21, 22, 23], [25, 26], [13, 22], [0, 1, 13, 14, 21, 22, 23, 24, 25, 26], [0, 1, 14, 21], [0, 1, 4, 5, 13, 14, 17, 20, 21, 22, 23, 24, 25, 26], [4, 5, 17], [15, 16], [0, 1, 2, 3, 4, 5, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [6, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1651


open D1651
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1651
namespace Bench.D1652
namespace D1652
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 17), (2, 18), (3, 4), (3, 17), (4, 5), (4, 14), (4, 17), (5, 6), (5, 14), (6, 7), (6, 11), (6, 14), (7, 8), (7, 11), (7, 12), (8, 9), (8, 12), (8, 15), (9, 10), (9, 15), (9, 16), (10, 16), (10, 19), (11, 12), (11, 13), (11, 14), (12, 13), (12, 15), (13, 14), (13, 15), (13, 17), (14, 17), (15, 16), (15, 17), (16, 17), (16, 18), (16, 19), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [26, 27, 39], [[26, 27, 39]]⟩,
  ⟨[(1, 2)], 1, [25, 28], [[25, 27, 28]]⟩,
  ⟨[(1, 3)], 1, [40, 41], [[39, 40, 41]]⟩,
  ⟨[(1, 4)], 1, [29, 43], [[28, 29, 43]]⟩,
  ⟨[(1, 4)], 2, [44, 45], [[41, 42, 44], [42, 43, 45]]⟩,
  ⟨[(1, 5)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(1, 4)], 2, [0, 4], [[4, 5, 45], [0, 2, 5]]⟩,
  ⟨[(1, 4)], 2, [3, 7], [[3, 4, 8], [7, 8, 44]]⟩,
  ⟨[(0, 5)], 1, [22, 24], [[22, 24, 26]]⟩,
  ⟨[], 1, [23, 34], [[23, 24, 34]]⟩,
  ⟨[(3, 6)], 2, [33, 37], [[33, 34, 36], [36, 37, 40]]⟩,
  ⟨[(6, 7)], 1, [30, 31], [[30, 31, 33]]⟩,
  ⟨[(3, 8)], 2, [19, 20], [[20, 21, 30], [19, 21, 23]]⟩,
  ⟨[(3, 7), (6, 8)], 2, [32, 38], [[31, 32, 35], [35, 37, 38]]⟩,
  ⟨[(6, 8)], 2, [16, 18], [[17, 18, 32], [16, 17, 20]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 18]]⟩,
  ⟨[(6, 8)], 2, [11, 13], [[11, 12, 15], [12, 13, 38]]⟩,
  ⟨[(0, 8)], 2, [6, 9], [[6, 7, 10], [9, 10, 13]]⟩,
  ⟨[(0, 1), (1, 4), (2, 8), (3, 9), (5, 6), (6, 7), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[150089, 2181705, 2147633737, 4681, 17386057, 139020873, 137, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [19], [], [], [16], [], [0], [], [], [0, 1], [], [2], [], [], [2, 4], [], [6], [], [], [10], [], [], [15], [], [25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26], [6, 9], [], [2, 4, 5], [6, 9, 11], [10, 14], [2, 4, 5, 7], [6, 9, 10, 11, 12, 14], [0, 1, 2, 3, 4, 5, 7, 8], [0, 1, 3], [15, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 24, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 24, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 26], [16, 17], [18, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1652


open D1652
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1652
namespace Bench.D1777
namespace D1777
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 13), (1, 18), (2, 3), (2, 13), (2, 17), (3, 4), (3, 17), (4, 5), (4, 12), (4, 17), (5, 6), (5, 12), (6, 7), (6, 11), (6, 12), (7, 8), (7, 11), (8, 9), (8, 11), (8, 14), (8, 16), (9, 10), (9, 15), (9, 16), (10, 15), (10, 18), (11, 12), (11, 14), (12, 13), (12, 14), (12, 17), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (14, 16), (15, 16), (15, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[], 1, [28, 42], [[28, 29, 42]]⟩,
  ⟨[], 1, [36, 39], [[36, 39, 42]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 39], [0, 2, 5]]⟩,
  ⟨[(0, 3)], 1, [37, 41], [[36, 37, 41]]⟩,
  ⟨[(1, 3)], 2, [25, 27], [[26, 27, 41], [25, 26, 28]]⟩,
  ⟨[], 1, [21, 24], [[21, 24, 27]]⟩,
  ⟨[(1, 4)], 2, [23, 35], [[23, 24, 40], [35, 37, 40]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 35]]⟩,
  ⟨[(5, 6)], 1, [34, 38], [[32, 34, 38]]⟩,
  ⟨[(0, 6)], 2, [3, 8], [[7, 8, 38], [3, 4, 7]]⟩,
  ⟨[(4, 6), (5, 7)], 2, [22, 30], [[30, 31, 33], [22, 23, 31]]⟩,
  ⟨[(6, 7)], 1, [19, 20], [[19, 20, 22]]⟩,
  ⟨[(6, 7)], 2, [16, 18], [[17, 18, 30], [16, 17, 20]]⟩,
  ⟨[(0, 8)], 1, [12, 13], [[12, 13, 34]]⟩,
  ⟨[(0, 9)], 2, [11, 14], [[11, 12, 15], [14, 15, 18]]⟩,
  ⟨[(0, 8), (5, 9)], 2, [6, 9], [[9, 10, 13], [6, 8, 10]]⟩,
  ⟨[(0, 2), (1, 4), (2, 8), (3, 9), (4, 8), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[150089, 4681, 17, 8997449, 69814857, 17386057, 265, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [21], [], [11], [], [], [1], [], [], [0, 1], [], [2], [], [], [2, 3], [], [6], [], [6, 7], [], [], [], [], [16], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [2, 3, 5], [6, 7, 9], [0, 1, 4, 10, 11, 12], [2, 3, 5, 6, 7, 8, 9], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [10, 11], [20, 21], [14], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1777


open D1777
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1777
namespace Bench.D1778
namespace D1778
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 14), (1, 18), (2, 3), (2, 14), (3, 4), (3, 14), (3, 17), (4, 5), (4, 17), (5, 6), (5, 13), (5, 17), (6, 7), (6, 12), (6, 13), (7, 8), (7, 12), (8, 9), (8, 11), (8, 12), (9, 10), (9, 11), (9, 15), (9, 16), (10, 16), (10, 18), (11, 12), (11, 13), (11, 15), (12, 13), (13, 14), (13, 15), (13, 17), (14, 15), (14, 16), (14, 17), (14, 18), (15, 16), (16, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[], 1, [28, 42], [[28, 29, 42]]⟩,
  ⟨[(0, 2)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 2, [4, 38], [[38, 40, 42], [4, 5, 40]]⟩,
  ⟨[], 1, [37, 41], [[37, 38, 41]]⟩,
  ⟨[(1, 3)], 2, [24, 26], [[24, 27, 28], [26, 27, 41]]⟩,
  ⟨[(1, 4)], 1, [34, 35], [[34, 35, 37]]⟩,
  ⟨[(1, 4)], 2, [25, 31], [[31, 32, 35], [25, 26, 32]]⟩,
  ⟨[(4, 5)], 1, [21, 22], [[21, 22, 25]]⟩,
  ⟨[(4, 5)], 2, [23, 33], [[22, 23, 30], [30, 31, 33]]⟩,
  ⟨[(5, 6)], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[(5, 6)], 2, [16, 18], [[17, 18, 33], [16, 17, 20]]⟩,
  ⟨[(1, 7)], 1, [36, 39], [[34, 36, 39]]⟩,
  ⟨[(1, 8)], 2, [13, 15], [[14, 15, 36], [13, 14, 18]]⟩,
  ⟨[(2, 8)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(1, 8)], 2, [6, 10], [[6, 7, 9], [9, 10, 39]]⟩,
  ⟨[(2, 8)], 2, [8, 11], [[11, 12, 15], [8, 10, 12]]⟩,
  ⟨[(3, 8), (4, 9), (5, 7), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4794697, 141641, 18761, 17, 69806409, 136915273, 1097, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [22], [], [4], [], [2, 4], [], [], [1], [], [], [0, 1], [], [], [6], [], [9], [], [], [9, 10], [], [13], [], [], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [9, 10, 11], [6, 8, 9, 10, 11, 12], [13, 15], [6, 8], [0, 1, 2, 3, 4, 5, 7], [6, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19], [2, 3, 4], [21, 22], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1778


open D1778
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1778
namespace Bench.D1779
namespace D1779
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 11), (1, 2), (1, 11), (1, 18), (2, 3), (2, 15), (2, 16), (2, 18), (3, 4), (3, 16), (3, 17), (4, 5), (4, 12), (4, 17), (5, 6), (5, 12), (6, 7), (6, 12), (6, 14), (7, 8), (7, 14), (8, 9), (8, 13), (8, 14), (9, 10), (9, 13), (10, 11), (10, 13), (11, 13), (11, 18), (12, 14), (12, 17), (13, 14), (13, 15), (13, 18), (14, 15), (14, 16), (14, 17), (15, 16), (15, 18), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [7, 9, 41], [[7, 9, 41]]⟩,
  ⟨[(1, 2)], 1, [3, 5], [[3, 5, 9]]⟩,
  ⟨[(1, 3)], 1, [35, 36], [[35, 36, 41]]⟩,
  ⟨[(1, 3)], 2, [4, 30], [[4, 5, 31], [30, 31, 36]]⟩,
  ⟨[(0, 4)], 1, [8, 40], [[7, 8, 40]]⟩,
  ⟨[(1, 4)], 2, [34, 38], [[37, 38, 40], [34, 35, 37]]⟩,
  ⟨[(0, 5)], 1, [28, 29], [[28, 29, 30]]⟩,
  ⟨[(5, 6)], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(3, 5)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(1, 5)], 1, [6, 11], [[6, 8, 11]]⟩,
  ⟨[(0, 5)], 2, [12, 39], [[38, 39, 42], [11, 12, 42]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 39]]⟩,
  ⟨[(5, 6)], 2, [10, 14], [[14, 15, 33], [10, 12, 15]]⟩,
  ⟨[], 1, [13, 17], [[13, 14, 17]]⟩,
  ⟨[(5, 7)], 2, [16, 20], [[16, 17, 19], [19, 20, 32]]⟩,
  ⟨[(3, 8)], 1, [26, 27], [[26, 27, 29]]⟩,
  ⟨[(4, 8)], 2, [23, 25], [[23, 24, 27], [24, 25, 34]]⟩,
  ⟨[(3, 8)], 2, [18, 21], [[18, 20, 22], [21, 22, 25]]⟩,
  ⟨[(0, 1), (1, 2), (3, 6), (4, 5), (5, 7), (6, 8), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 17481, 19211337, 1123401, 137, 265, 4169, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [14], [], [], [], [], [23], [], [13], [], [], [], [9], [], [7], [], [5, 7], [], [], [0], [], [], [0, 1], [], [2], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], [2, 4], [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24], [14, 20], [5, 6, 7], [8, 9], [0, 1, 3], [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19], [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 22, 23, 24], [5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 19], [5, 6, 7, 8, 9, 10, 11, 12, 13], [5, 6, 7, 8, 9, 10], [19], [23, 24], [12, 13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1779


open D1779
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1779
namespace Bench.D2630
namespace D2630
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 14), (1, 18), (2, 3), (2, 13), (2, 14), (3, 4), (3, 13), (4, 5), (4, 12), (4, 13), (5, 6), (5, 11), (5, 12), (6, 7), (6, 11), (6, 17), (7, 8), (7, 16), (7, 17), (8, 9), (8, 15), (8, 16), (9, 10), (9, 15), (10, 15), (10, 18), (11, 12), (11, 14), (11, 17), (12, 13), (12, 14), (13, 14), (14, 15), (14, 16), (14, 17), (14, 18), (15, 16), (15, 18), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [14, 15, 18], [[14, 15, 18]]⟩,
  ⟨[], 1, [19, 32], [[18, 19, 32]]⟩,
  ⟨[(1, 3)], 1, [16, 30], [[15, 16, 30]]⟩,
  ⟨[(1, 3)], 2, [34, 38], [[31, 32, 38], [30, 31, 34]]⟩,
  ⟨[(3, 4)], 1, [33, 35], [[33, 34, 35]]⟩,
  ⟨[(1, 5)], 2, [11, 13], [[11, 12, 16], [12, 13, 33]]⟩,
  ⟨[(1, 5)], 1, [7, 8], [[7, 8, 35]]⟩,
  ⟨[(1, 6)], 2, [6, 9], [[9, 10, 13], [6, 7, 10]]⟩,
  ⟨[(3, 6)], 1, [37, 42], [[37, 38, 42]]⟩,
  ⟨[(2, 6)], 2, [17, 21], [[21, 22, 42], [17, 19, 22]]⟩,
  ⟨[], 1, [20, 25], [[20, 21, 25]]⟩,
  ⟨[(2, 7)], 2, [24, 36], [[36, 37, 40], [24, 25, 40]]⟩,
  ⟨[(1, 8)], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[(1, 8)], 2, [5, 41], [[4, 5, 39], [36, 39, 41]]⟩,
  ⟨[(8, 9)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [29], [[1, 2, 29]]⟩,
  ⟨[(8, 9)], 2, [28], [[28, 29, 41]]⟩,
  ⟨[(7, 8)], 2, [23, 26], [[23, 24, 27], [26, 27, 28]]⟩,
  ⟨[(0, 7), (2, 5), (5, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[35401, 4681, 137, 17, 17975881, 2247241, 543305, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [4], [], [], [7], [], [15], [], [], [14, 15], [], [], [17], [], [24], [], [], [], [12], [], [], [10], [], [0], [0, 1], [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [17, 22], [7, 14, 15, 16, 17, 18, 19, 21, 22], [23, 24], [14, 15, 18], [7, 14, 15, 16, 18, 19], [7, 16], [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [7, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [4, 5], [9, 10], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [11, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2630


open D2630
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2630
noncomputable def D1627seed1_0 := weave 16 Bench.D1627.init Bench.D1628.init
noncomputable def D1627seed1_1 := weave 16 Bench.D1651.init Bench.D1652.init
noncomputable def D1627seed1_2 := weave 16 Bench.D1777.init Bench.D1778.init
noncomputable def D1627seed1_3 := weave 16 Bench.D1779.init Bench.D2630.init
noncomputable def D1627seed2_0 := weave 17 D1627seed1_0 D1627seed1_1
noncomputable def D1627seed2_1 := weave 17 D1627seed1_2 D1627seed1_3
noncomputable def D1627seed3_0 := weave 18 D1627seed2_0 D1627seed2_1
theorem D1627v0 : Verified Wide11x3.dims Wide11x3.wires D1627seed3_0 0 D1627seed3_0 := start _ _ _
theorem D1627ck7 : checkChunk Wide11x3.dims Wide11x3.wires (validMask Wide11x3.dims) 7 D1627seed3_0 = true := by decide +kernel
theorem D1627v7 : Verified Wide11x3.dims Wide11x3.wires D1627seed3_0 7 (validMask Wide11x3.dims) := chunk_verified (n:=7) Wide11x3.good Wide11x3.perm D1627v0 D1627ck7
theorem D1627split3_0 : Full Wide11x2.dims Wide11x2.wires D1627seed2_0 7 ∧ Full Wide11x2.dims Wide11x2.wires D1627seed2_1 7 :=
  split_batch (n:=18) Wide11x2.good Wide11x3.good Wide11x3.mapped rfl D1627v7
theorem D1627split2_0 : Full Wide11x1.dims Wide11x1.wires D1627seed1_0 7 ∧ Full Wide11x1.dims Wide11x1.wires D1627seed1_1 7 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D1627split3_0.1
theorem D1627split2_1 : Full Wide11x1.dims Wide11x1.wires D1627seed1_2 7 ∧ Full Wide11x1.dims Wide11x1.wires D1627seed1_3 7 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D1627split3_0.2
theorem D1627split1_0 : Full gs net Bench.D1627.init 7 ∧ Full gs net Bench.D1628.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D1627split2_0.1
theorem D1627split1_1 : Full gs net Bench.D1651.init 7 ∧ Full gs net Bench.D1652.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D1627split2_0.2
theorem D1627split1_2 : Full gs net Bench.D1777.init 7 ∧ Full gs net Bench.D1778.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D1627split2_1.1
theorem D1627split1_3 : Full gs net Bench.D1779.init 7 ∧ Full gs net Bench.D2630.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D1627split2_1.2
theorem Bench.D1627.result : Certified Bench.D1627.D1627.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1627.program_ok routing D1627split1_0.1
#print axioms Bench.D1627.result
theorem Bench.D1628.result : Certified Bench.D1628.D1628.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1628.program_ok routing D1627split1_0.2
#print axioms Bench.D1628.result
theorem Bench.D1651.result : Certified Bench.D1651.D1651.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1651.program_ok routing D1627split1_1.1
#print axioms Bench.D1651.result
theorem Bench.D1652.result : Certified Bench.D1652.D1652.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1652.program_ok routing D1627split1_1.2
#print axioms Bench.D1652.result
theorem Bench.D1777.result : Certified Bench.D1777.D1777.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1777.program_ok routing D1627split1_2.1
#print axioms Bench.D1777.result
theorem Bench.D1778.result : Certified Bench.D1778.D1778.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1778.program_ok routing D1627split1_2.2
#print axioms Bench.D1778.result
theorem Bench.D1779.result : Certified Bench.D1779.D1779.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1779.program_ok routing D1627split1_3.1
#print axioms Bench.D1779.result
theorem Bench.D2630.result : Certified Bench.D2630.D2630.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2630.program_ok routing D1627split1_3.2
#print axioms Bench.D2630.result
