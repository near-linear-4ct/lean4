import Wide11x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D0298
namespace D0298
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 12), (2, 15), (2, 16), (3, 4), (3, 15), (4, 5), (4, 13), (4, 15), (5, 6), (5, 13), (5, 14), (6, 7), (6, 14), (7, 8), (7, 11), (7, 14), (8, 9), (8, 11), (8, 17), (9, 10), (9, 17), (10, 17), (10, 18), (11, 12), (11, 13), (11, 14), (11, 15), (11, 17), (12, 15), (12, 16), (12, 17), (13, 14), (13, 15), (16, 17), (16, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [7, 9, 36], [[7, 9, 36]]⟩,
  ⟨[], 1, [37, 40], [[36, 37, 40]]⟩,
  ⟨[(1, 3)], 1, [3, 4], [[3, 4, 9]]⟩,
  ⟨[(1, 3)], 2, [5, 42], [[40, 41, 42], [4, 5, 41]]⟩,
  ⟨[(2, 4)], 1, [30, 34], [[30, 34, 37]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 34]]⟩,
  ⟨[], 1, [23, 27], [[23, 25, 27]]⟩,
  ⟨[(2, 6)], 2, [26, 29], [[26, 27, 28], [28, 29, 42]]⟩,
  ⟨[], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(3, 6)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(0, 5), (4, 6)], 2, [8, 33], [[30, 33, 35], [7, 8, 35]]⟩,
  ⟨[], 1, [31, 39], [[31, 33, 39]]⟩,
  ⟨[(5, 7)], 1, [6, 11], [[6, 8, 11]]⟩,
  ⟨[(5, 7)], 2, [10, 13], [[13, 14, 39], [10, 11, 14]]⟩,
  ⟨[(0, 8)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[(6, 8)], 2, [22, 38], [[21, 22, 32], [31, 32, 38]]⟩,
  ⟨[(0, 8)], 2, [12, 17], [[12, 13, 16], [16, 17, 38]]⟩,
  ⟨[(0, 8)], 2, [15, 18], [[18, 19, 22], [15, 17, 19]]⟩,
  ⟨[(0, 4), (2, 5), (3, 7), (5, 8), (6, 9), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2397257, 137, 9289, 136265, 265, 17, 34903113, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [13], [], [], [], [22], [], [9], [], [], [8, 9], [], [2], [], [], [1], [], [], [0, 1], [], [6], [], [], [17], [15, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 5], [0, 1, 4], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10], [6, 18], [12], [22, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 19], [2, 3], [7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 19, 22, 23, 24], [13, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0298


open D0298
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0298
namespace Bench.D0299
namespace D0299
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 17), (1, 18), (2, 3), (2, 17), (3, 4), (3, 16), (3, 17), (4, 5), (4, 16), (5, 6), (5, 12), (5, 13), (5, 16), (6, 7), (6, 13), (7, 8), (7, 11), (7, 13), (8, 9), (8, 11), (8, 15), (9, 10), (9, 14), (9, 15), (10, 14), (10, 18), (11, 12), (11, 13), (11, 15), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (14, 15), (14, 17), (14, 18), (16, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 1, [28, 40], [[28, 29, 40]]⟩,
  ⟨[(0, 2)], 2, [4, 39], [[4, 5, 42], [39, 40, 42]]⟩,
  ⟨[], 1, [34, 37], [[34, 37, 39]]⟩,
  ⟨[(3, 4)], 1, [35, 38], [[34, 35, 38]]⟩,
  ⟨[(0, 4)], 2, [25, 27], [[26, 27, 38], [25, 26, 28]]⟩,
  ⟨[(0, 5)], 1, [30, 32], [[30, 32, 35]]⟩,
  ⟨[(0, 5)], 2, [22, 23], [[23, 24, 32], [22, 24, 27]]⟩,
  ⟨[], 1, [19, 20], [[19, 20, 23]]⟩,
  ⟨[(0, 6)], 2, [21, 33], [[20, 21, 31], [30, 31, 33]]⟩,
  ⟨[(3, 7)], 1, [36, 41], [[36, 37, 41]]⟩,
  ⟨[(3, 8)], 2, [15, 16], [[14, 16, 36], [14, 15, 33]]⟩,
  ⟨[(6, 8)], 2, [13, 17], [[17, 18, 21], [13, 15, 18]]⟩,
  ⟨[(2, 8)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(3, 8)], 2, [6, 9], [[6, 7, 10], [9, 10, 41]]⟩,
  ⟨[(6, 8)], 2, [8, 11], [[8, 9, 12], [11, 12, 16]]⟩,
  ⟨[(0, 1), (1, 3), (2, 6), (3, 8), (4, 9), (5, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1190217, 18761, 35145, 71969097, 17443145, 585, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [23], [], [4], [], [], [2, 4], [], [0], [], [], [], [0, 1], [], [6], [], [], [5, 6], [], [12], [], [], [], [14], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [5, 6, 8, 10, 11], [5, 6, 10], [12, 13], [8], [5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 18], [5, 6, 8, 10, 11, 12, 13, 15], [0, 1, 7], [0, 1, 2, 3, 4, 7, 9], [14, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23], [2, 3, 4], [20, 23]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0299


open D0299
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0299
namespace Bench.D0300
namespace D0300
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 12), (1, 18), (2, 3), (2, 12), (2, 17), (3, 4), (3, 13), (3, 17), (4, 5), (4, 13), (5, 6), (5, 11), (5, 13), (6, 7), (6, 11), (6, 16), (7, 8), (7, 14), (7, 16), (8, 9), (8, 14), (8, 15), (9, 10), (9, 15), (10, 15), (10, 18), (11, 13), (11, 16), (11, 17), (12, 14), (12, 17), (12, 18), (13, 17), (14, 15), (14, 16), (14, 17), (14, 18), (15, 18), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 39], [[33, 34, 39]]⟩,
  ⟨[], 1, [38, 42], [[38, 39, 42]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 42]]⟩,
  ⟨[(1, 4)], 1, [7, 8], [[7, 8, 34]]⟩,
  ⟨[], 1, [6, 11], [[6, 8, 11]]⟩,
  ⟨[(1, 5)], 2, [10, 30], [[10, 11, 36], [30, 32, 36]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 30]]⟩,
  ⟨[(5, 6)], 2, [9, 12], [[9, 10, 13], [12, 13, 16]]⟩,
  ⟨[(3, 6), (5, 7)], 2, [14, 19], [[14, 15, 18], [18, 19, 31]]⟩,
  ⟨[(4, 7)], 1, [3, 4], [[3, 4, 7]]⟩,
  ⟨[(0, 7)], 2, [5, 40], [[4, 5, 35], [33, 35, 40]]⟩,
  ⟨[(7, 8)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [29], [[1, 2, 29]]⟩,
  ⟨[(7, 8)], 2, [28, 37], [[28, 29, 41], [37, 40, 41]]⟩,
  ⟨[(2, 8), (4, 9)], 2, [17, 21], [[21, 22, 38], [17, 19, 22]]⟩,
  ⟨[(4, 8)], 2, [20, 25], [[24, 25, 37], [20, 21, 24]]⟩,
  ⟨[(2, 8)], 2, [23, 26], [[26, 27, 28], [23, 25, 27]]⟩,
  ⟨[(0, 7), (1, 7), (2, 7), (4, 5), (5, 6)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37449, 17, 1097, 2249289, 34755145, 545353, 265, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [9], [], [12], [], [], [], [20], [], [15], [], [], [15, 16], [], [13], [], [], [], [5], [], [3], [], [], [1], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [15, 16, 17], [13, 14], [15, 16, 17, 18, 19, 20], [4, 5, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [12, 21], [9, 10], [18, 20], [2, 3], [4, 5], [4, 5, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23], [4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [13, 14, 15, 16, 17, 18, 19, 20, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0300


open D0300
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0300
namespace Bench.D0301
namespace D0301
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 15), (1, 18), (2, 3), (2, 15), (2, 16), (3, 4), (3, 16), (4, 5), (4, 14), (4, 16), (5, 6), (5, 12), (5, 14), (6, 7), (6, 12), (7, 8), (7, 11), (7, 12), (8, 9), (8, 11), (9, 10), (9, 11), (9, 13), (10, 13), (10, 17), (10, 18), (11, 12), (11, 13), (12, 13), (12, 14), (12, 17), (13, 17), (14, 16), (14, 17), (15, 16), (15, 17), (15, 18), (16, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [7, 8, 38], [[7, 8, 38]]⟩,
  ⟨[], 1, [39, 41], [[38, 39, 41]]⟩,
  ⟨[(2, 3)], 1, [40, 42], [[39, 40, 42]]⟩,
  ⟨[(0, 4)], 2, [3, 5], [[4, 5, 40], [3, 4, 7]]⟩,
  ⟨[(0, 4)], 1, [28, 29], [[28, 29, 42]]⟩,
  ⟨[(4, 5)], 1, [27, 35], [[27, 28, 35]]⟩,
  ⟨[(5, 6)], 1, [24, 26], [[24, 26, 27]]⟩,
  ⟨[(5, 7)], 1, [32, 34], [[32, 34, 35]]⟩,
  ⟨[(5, 8)], 2, [25, 30], [[30, 31, 32], [25, 26, 31]]⟩,
  ⟨[(4, 8)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(0, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 6), (5, 7)], 2, [33, 36], [[33, 34, 37], [36, 37, 41]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 36]]⟩,
  ⟨[(1, 7)], 2, [6, 9], [[6, 8, 10], [9, 10, 13]]⟩,
  ⟨[(1, 7), (6, 8)], 2, [11, 15], [[15, 16, 33], [11, 12, 16]]⟩,
  ⟨[(4, 8)], 1, [20, 21], [[20, 21, 30]]⟩,
  ⟨[(0, 9)], 2, [19, 22], [[19, 20, 23], [22, 23, 25]]⟩,
  ⟨[(0, 8), (4, 9)], 2, [14, 17], [[14, 15, 18], [17, 18, 21]]⟩,
  ⟨[(0, 5), (1, 3), (2, 3), (3, 6), (4, 7), (5, 8), (6, 9), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1198665, 35401, 71977545, 4681, 17, 265, 290081353, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [12], [], [21], [], [], [7], [], [], [7, 8], [], [], [6], [], [0], [], [], [0, 1], [], [2], [], [2, 3], [], [17], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 4], [2, 3, 15], [0, 1, 2, 3, 4, 14, 15], [5, 6], [0, 1, 2, 3, 4, 14, 15, 16, 17, 18], [17, 18], [7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 10, 14, 15, 16, 17, 18], [21, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 21, 23, 24], [12, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0301


open D0301
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0301
namespace Bench.D0302
namespace D0302
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 18), (1, 19), (2, 3), (2, 15), (2, 19), (3, 4), (3, 12), (3, 15), (4, 5), (4, 12), (5, 6), (5, 11), (5, 12), (5, 14), (6, 7), (6, 14), (7, 8), (7, 13), (7, 14), (8, 9), (8, 13), (9, 10), (9, 13), (9, 16), (10, 16), (10, 17), (10, 18), (11, 12), (11, 14), (11, 15), (11, 16), (12, 15), (13, 14), (13, 16), (14, 16), (15, 16), (15, 17), (15, 19), (16, 17), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [7, 8, 41], [[7, 8, 41]]⟩,
  ⟨[(1, 2)], 1, [3, 5], [[3, 5, 8]]⟩,
  ⟨[], 1, [4, 45], [[4, 5, 45]]⟩,
  ⟨[(1, 3)], 2, [40, 43], [[43, 44, 45], [40, 41, 44]]⟩,
  ⟨[(1, 4)], 1, [0, 2], [[0, 2, 4]]⟩,
  ⟨[], 1, [30], [[1, 2, 30]]⟩,
  ⟨[(1, 4)], 2, [29], [[29, 30, 43]]⟩,
  ⟨[(0, 4)], 1, [6, 11], [[6, 7, 11]]⟩,
  ⟨[], 1, [10, 35], [[10, 11, 35]]⟩,
  ⟨[], 1, [31, 33], [[31, 33, 35]]⟩,
  ⟨[(6, 7)], 1, [15, 16], [[15, 16, 31]]⟩,
  ⟨[(5, 7)], 2, [9, 12], [[12, 13, 16], [9, 10, 13]]⟩,
  ⟨[(3, 7), (6, 8)], 2, [34, 42], [[33, 34, 39], [39, 40, 42]]⟩,
  ⟨[(5, 8)], 2, [17, 38], [[32, 34, 38], [15, 17, 32]]⟩,
  ⟨[(0, 7), (5, 8)], 2, [28], [[28, 29, 42]]⟩,
  ⟨[(5, 7)], 1, [36, 37], [[36, 37, 38]]⟩,
  ⟨[(5, 7)], 2, [25, 26], [[26, 27, 37], [25, 27, 28]]⟩,
  ⟨[(0, 8)], 1, [14, 19], [[14, 17, 19]]⟩,
  ⟨[(5, 8)], 2, [18, 21], [[18, 19, 22], [21, 22, 36]]⟩,
  ⟨[(0, 8)], 2, [20, 23], [[20, 21, 24], [23, 24, 26]]⟩,
  ⟨[(0, 1), (1, 2), (2, 4), (4, 6), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37449, 1097, 2380361, 135753, 137, 143938121, 580145737, 4, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [21], [], [], [], [25], [], [], [18], [], [14], [], [], [13, 14], [], [], [4], [], [], [2, 4], [], [0], [], [0, 1], [], [6], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26], [13, 14, 15], [10], [13, 14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 7, 9, 10], [17, 18], [2, 3, 4], [0, 1, 5], [0, 1, 2, 3, 4, 5, 7], [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 13, 14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [25, 26], [6, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 23, 25, 26], [21, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0302


open D0302
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0302
namespace Bench.D0309
namespace D0309
noncomputable def patch : Patch := ⟨11, 10, [(0, 1), (0, 10), (0, 19), (1, 2), (1, 15), (1, 16), (1, 19), (2, 3), (2, 16), (2, 18), (3, 4), (3, 18), (4, 5), (4, 17), (4, 18), (5, 6), (5, 12), (5, 15), (5, 17), (6, 7), (6, 12), (6, 13), (7, 8), (7, 11), (7, 13), (8, 9), (8, 11), (8, 14), (9, 10), (9, 14), (10, 14), (10, 19), (11, 13), (11, 14), (11, 19), (11, 20), (12, 13), (12, 15), (12, 20), (13, 20), (14, 19), (15, 16), (15, 17), (15, 19), (15, 20), (16, 17), (16, 18), (17, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 35, 48], [[34, 35, 48]]⟩,
  ⟨[(1, 2)], 1, [32, 39], [[32, 35, 39]]⟩,
  ⟨[(1, 3)], 1, [43, 44], [[43, 44, 48]]⟩,
  ⟨[(1, 3)], 2, [36, 37], [[36, 38, 39], [37, 38, 44]]⟩,
  ⟨[(2, 4)], 1, [23, 24], [[23, 24, 32]]⟩,
  ⟨[(3, 4)], 2, [19, 20], [[20, 21, 36], [19, 21, 24]]⟩,
  ⟨[(1, 5)], 1, [4, 6], [[4, 6, 43]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(0, 6)], 2, [30, 33], [[33, 34, 40], [30, 31, 40]]⟩,
  ⟨[(3, 6)], 2, [22, 27], [[26, 27, 33], [22, 23, 26]]⟩,
  ⟨[(1, 6), (2, 7)], 2, [15, 17], [[16, 17, 37], [15, 16, 20]]⟩,
  ⟨[(2, 6), (3, 7)], 2, [25, 28], [[28, 29, 30], [25, 27, 29]]⟩,
  ⟨[(5, 7)], 1, [5, 41], [[4, 5, 41]]⟩,
  ⟨[(3, 7)], 2, [18, 45], [[41, 42, 45], [17, 18, 42]]⟩,
  ⟨[(3, 8)], 1, [3, 8], [[3, 5, 8]]⟩,
  ⟨[(3, 8)], 2, [9, 47], [[8, 9, 46], [45, 46, 47]]⟩,
  ⟨[], 1, [13, 14], [[13, 14, 47]]⟩,
  ⟨[(8, 9)], 2, [7, 10], [[7, 9, 11], [10, 11, 14]]⟩,
  ⟨[(7, 9), (8, 10)], 2, [12], [[12, 13, 18]]⟩,
  ⟨[(1, 3), (2, 7), (3, 8), (4, 9), (5, 7), (6, 9), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[8950921, 70793, 2135177, 138974345, 17, 33, 9353, 521, 4, 34368689289],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [], [], [], [], [19], [], [6], [], [], [1], [], [], [1, 2], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0], [], [13], [], [], [], [22], [], [15], [], [], [11], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [22, 23], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [], [13, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12], [13, 21, 22, 23, 24, 27], [22, 23, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [9], [1, 2, 3, 4, 5, 6, 7, 9], [19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 21, 22, 23, 24, 25, 27], [1, 2, 3, 4, 5, 6], [4, 6], [1, 2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0309


open D0309
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0309
namespace Bench.D0310
namespace D0310
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 12), (1, 2), (1, 12), (1, 18), (2, 3), (2, 17), (2, 18), (3, 4), (3, 16), (3, 17), (4, 5), (4, 16), (5, 6), (5, 14), (5, 16), (6, 7), (6, 14), (6, 15), (7, 8), (7, 15), (8, 9), (8, 11), (8, 15), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12), (11, 13), (11, 15), (12, 13), (12, 18), (13, 15), (13, 17), (13, 18), (14, 15), (14, 16), (14, 17), (15, 17), (16, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 28], [[1, 2, 28]]⟩,
  ⟨[], 1, [27, 29], [[27, 28, 29]]⟩,
  ⟨[(0, 2)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(0, 3)], 1, [30, 32], [[29, 30, 32]]⟩,
  ⟨[(0, 3)], 2, [5, 36], [[4, 5, 33], [32, 33, 36]]⟩,
  ⟨[(0, 4)], 1, [31, 34], [[30, 31, 34]]⟩,
  ⟨[(0, 4)], 2, [40, 42], [[35, 36, 42], [34, 35, 40]]⟩,
  ⟨[(3, 4)], 2, [3, 7], [[7, 8, 42], [3, 5, 8]]⟩,
  ⟨[(0, 5)], 1, [23, 24], [[23, 24, 31]]⟩,
  ⟨[(1, 6)], 2, [22, 25], [[25, 26, 27], [22, 23, 26]]⟩,
  ⟨[(3, 6)], 1, [37, 39], [[37, 39, 40]]⟩,
  ⟨[], 1, [38, 41], [[38, 39, 41]]⟩,
  ⟨[(0, 7)], 2, [6, 10], [[10, 11, 41], [6, 7, 11]]⟩,
  ⟨[(0, 8)], 1, [15, 16], [[15, 16, 38]]⟩,
  ⟨[(6, 9)], 2, [14, 19], [[14, 15, 18], [18, 19, 37]]⟩,
  ⟨[(0, 8), (6, 9)], 2, [9, 12], [[9, 10, 13], [12, 13, 16]]⟩,
  ⟨[(1, 8), (6, 9)], 2, [17, 20], [[20, 21, 24], [17, 19, 21]]⟩,
  ⟨[(0, 2), (1, 4), (2, 7), (3, 4), (4, 6), (5, 7), (6, 8), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9589321, 4, 1083331145, 37449, 545353, 1097, 137, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [22], [], [], [], [15], [], [], [8], [], [2], [], [], [2, 3], [], [4], [], [], [1], [], [], [0, 1], [], [12], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [], [0, 1, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 22], [19, 22], [0, 1, 13, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18], [4, 5], [2, 3, 6], [2, 3, 6, 7, 8, 9], [2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 8], [14, 15]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0310


open D0310
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0310
namespace Bench.D1588
namespace D1588
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 13), (1, 18), (2, 3), (2, 13), (2, 15), (3, 4), (3, 15), (4, 5), (4, 11), (4, 15), (4, 17), (5, 6), (5, 17), (6, 7), (6, 16), (6, 17), (7, 8), (7, 12), (7, 16), (8, 9), (8, 12), (9, 10), (9, 12), (9, 14), (10, 14), (10, 18), (11, 13), (11, 15), (11, 16), (11, 17), (12, 13), (12, 14), (12, 16), (13, 14), (13, 15), (13, 16), (13, 18), (14, 18), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[], 1, [28, 41], [[28, 29, 41]]⟩,
  ⟨[], 1, [37, 40], [[37, 40, 41]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 40], [0, 2, 5]]⟩,
  ⟨[(0, 3)], 1, [34, 35], [[34, 35, 37]]⟩,
  ⟨[(3, 4)], 1, [36, 39], [[34, 36, 39]]⟩,
  ⟨[(4, 5)], 1, [21, 22], [[21, 22, 36]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 22]]⟩,
  ⟨[(4, 7)], 1, [30, 32], [[30, 32, 39]]⟩,
  ⟨[(4, 7)], 2, [19, 33], [[18, 19, 42], [32, 33, 42]]⟩,
  ⟨[(1, 7), (3, 8)], 2, [25, 26], [[25, 27, 28], [26, 27, 35]]⟩,
  ⟨[(5, 7)], 2, [20, 23], [[23, 24, 26], [20, 21, 24]]⟩,
  ⟨[(4, 8)], 1, [31, 38], [[30, 31, 38]]⟩,
  ⟨[(3, 9)], 2, [13, 14], [[12, 13, 31], [12, 14, 33]]⟩,
  ⟨[(1, 8)], 2, [11, 15], [[11, 14, 16], [15, 16, 19]]⟩,
  ⟨[(0, 8), (3, 9)], 2, [3, 8], [[3, 4, 7], [7, 8, 38]]⟩,
  ⟨[(1, 8)], 2, [6, 9], [[9, 10, 13], [6, 8, 10]]⟩,
  ⟨[(0, 2), (2, 8), (3, 9), (4, 8), (5, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 2263625, 17, 143821385, 265, 297545, 16969, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [21], [], [2], [], [], [1], [], [], [0, 1], [], [], [4], [], [], [4, 5], [], [], [16], [], [10], [], [9, 10], [], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 2, 3, 6, 8], [0, 1, 6], [4, 5, 7, 13, 14], [7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 16, 17, 18], [9, 10, 12], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15], [20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [4, 5, 13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1588


open D1588
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1588
noncomputable def D0298seed1_0 := weave 16 Bench.D0298.init Bench.D0299.init
noncomputable def D0298seed1_1 := weave 16 Bench.D0300.init Bench.D0301.init
noncomputable def D0298seed1_2 := weave 16 Bench.D0302.init Bench.D0309.init
noncomputable def D0298seed1_3 := weave 16 Bench.D0310.init Bench.D1588.init
noncomputable def D0298seed2_0 := weave 17 D0298seed1_0 D0298seed1_1
noncomputable def D0298seed2_1 := weave 17 D0298seed1_2 D0298seed1_3
noncomputable def D0298seed3_0 := weave 18 D0298seed2_0 D0298seed2_1
theorem D0298v0 : Verified Wide11x3.dims Wide11x3.wires D0298seed3_0 0 D0298seed3_0 := start _ _ _
theorem D0298ck7 : checkChunk Wide11x3.dims Wide11x3.wires (validMask Wide11x3.dims) 7 D0298seed3_0 = true := by decide +kernel
theorem D0298v7 : Verified Wide11x3.dims Wide11x3.wires D0298seed3_0 7 (validMask Wide11x3.dims) := chunk_verified (n:=7) Wide11x3.good Wide11x3.perm D0298v0 D0298ck7
theorem D0298split3_0 : Full Wide11x2.dims Wide11x2.wires D0298seed2_0 7 ∧ Full Wide11x2.dims Wide11x2.wires D0298seed2_1 7 :=
  split_batch (n:=18) Wide11x2.good Wide11x3.good Wide11x3.mapped rfl D0298v7
theorem D0298split2_0 : Full Wide11x1.dims Wide11x1.wires D0298seed1_0 7 ∧ Full Wide11x1.dims Wide11x1.wires D0298seed1_1 7 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0298split3_0.1
theorem D0298split2_1 : Full Wide11x1.dims Wide11x1.wires D0298seed1_2 7 ∧ Full Wide11x1.dims Wide11x1.wires D0298seed1_3 7 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0298split3_0.2
theorem D0298split1_0 : Full gs net Bench.D0298.init 7 ∧ Full gs net Bench.D0299.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0298split2_0.1
theorem D0298split1_1 : Full gs net Bench.D0300.init 7 ∧ Full gs net Bench.D0301.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0298split2_0.2
theorem D0298split1_2 : Full gs net Bench.D0302.init 7 ∧ Full gs net Bench.D0309.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0298split2_1.1
theorem D0298split1_3 : Full gs net Bench.D0310.init 7 ∧ Full gs net Bench.D1588.init 7 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0298split2_1.2
theorem Bench.D0298.result : Certified Bench.D0298.D0298.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0298.program_ok routing D0298split1_0.1
#print axioms Bench.D0298.result
theorem Bench.D0299.result : Certified Bench.D0299.D0299.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0299.program_ok routing D0298split1_0.2
#print axioms Bench.D0299.result
theorem Bench.D0300.result : Certified Bench.D0300.D0300.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0300.program_ok routing D0298split1_1.1
#print axioms Bench.D0300.result
theorem Bench.D0301.result : Certified Bench.D0301.D0301.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0301.program_ok routing D0298split1_1.2
#print axioms Bench.D0301.result
theorem Bench.D0302.result : Certified Bench.D0302.D0302.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0302.program_ok routing D0298split1_2.1
#print axioms Bench.D0302.result
theorem Bench.D0309.result : Certified Bench.D0309.D0309.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0309.program_ok routing D0298split1_2.2
#print axioms Bench.D0309.result
theorem Bench.D0310.result : Certified Bench.D0310.D0310.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0310.program_ok routing D0298split1_3.1
#print axioms Bench.D0310.result
theorem Bench.D1588.result : Certified Bench.D1588.D1588.patch 7 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1588.program_ok routing D0298split1_3.2
#print axioms Bench.D1588.result
