import Wide11x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D0352
namespace D0352
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 11), (1, 2), (1, 11), (1, 16), (2, 3), (2, 16), (3, 4), (3, 15), (3, 16), (4, 5), (4, 15), (4, 19), (5, 6), (5, 12), (5, 14), (5, 19), (6, 7), (6, 14), (7, 8), (7, 14), (7, 17), (8, 9), (8, 17), (9, 10), (9, 17), (9, 18), (10, 11), (10, 18), (11, 12), (11, 13), (11, 16), (11, 18), (12, 13), (12, 14), (12, 17), (12, 18), (12, 19), (13, 15), (13, 16), (13, 19), (14, 17), (15, 16), (15, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [30, 31, 34], [[30, 31, 34]]⟩,
  ⟨[], 1, [38, 41], [[34, 38, 41]]⟩,
  ⟨[], 1, [39, 44], [[39, 41, 44]]⟩,
  ⟨[(1, 4)], 2, [32, 43], [[31, 32, 40], [39, 40, 43]]⟩,
  ⟨[(0, 4)], 1, [33, 37], [[30, 33, 37]]⟩,
  ⟨[(4, 5)], 1, [28, 29], [[28, 29, 33]]⟩,
  ⟨[(5, 6)], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(3, 5)], 2, [0, 5], [[0, 2, 4], [4, 5, 32]]⟩,
  ⟨[(1, 6)], 1, [12, 13], [[12, 13, 44]]⟩,
  ⟨[(2, 6)], 2, [11, 15], [[15, 17, 38], [11, 13, 17]]⟩,
  ⟨[(3, 7)], 1, [25, 27], [[25, 27, 29]]⟩,
  ⟨[(4, 7)], 2, [26, 36], [[26, 27, 45], [36, 37, 45]]⟩,
  ⟨[(0, 7), (2, 8)], 2, [8, 10], [[9, 10, 43], [8, 9, 12]]⟩,
  ⟨[(2, 7), (3, 8)], 2, [16, 42], [[35, 36, 42], [15, 16, 35]]⟩,
  ⟨[(0, 8)], 1, [23, 24], [[23, 24, 26]]⟩,
  ⟨[(0, 8)], 2, [20, 21], [[21, 22, 42], [20, 22, 24]]⟩,
  ⟨[(1, 8), (3, 9)], 2, [3, 6], [[3, 5, 7], [6, 7, 10]]⟩,
  ⟨[(3, 8), (7, 9)], 2, [14, 18], [[18, 19, 21], [14, 16, 19]]⟩,
  ⟨[(0, 5), (1, 3), (2, 7), (3, 7), (4, 6), (5, 8), (6, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 35145, 2147483652, 67913, 585, 33, 4475209, 143935817, 8521],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [17], [], [], [2], [], [], [2, 3], [], [10], [], [], [], [], [15], [], [1], [], [0, 1], [], [], [5], [], [5, 6], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26], [13], [2, 3, 9, 10, 14, 15, 16, 17, 18, 22, 23, 24, 25, 26], [], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26], [2, 3, 9, 10, 14, 15, 16, 17, 18, 22, 23, 24, 25], [8], [0, 1, 4, 7, 8], [0, 1, 4, 5, 6, 7, 8, 11, 12], [14, 15], [2, 3, 9, 17, 18, 22, 23], [17, 18, 22], [2, 3, 9, 10, 16, 17, 18, 22, 23, 24], [0, 1, 4], [2, 3, 9], [10, 16], [5, 6, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0352


open D0352
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0352
namespace Bench.D0805
namespace D0805
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 18), (3, 4), (3, 14), (3, 18), (4, 5), (4, 14), (5, 6), (5, 11), (5, 14), (6, 7), (6, 11), (7, 8), (7, 11), (7, 12), (8, 9), (8, 12), (8, 16), (9, 10), (9, 16), (10, 15), (10, 16), (10, 17), (10, 19), (11, 12), (11, 14), (12, 13), (12, 14), (12, 15), (12, 16), (13, 14), (13, 15), (13, 17), (13, 18), (14, 18), (15, 16), (15, 17), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [26, 28, 42], [[26, 28, 42]]⟩,
  ⟨[(1, 2)], 1, [29, 44], [[28, 29, 44]]⟩,
  ⟨[(1, 3)], 1, [37, 38], [[37, 38, 42]]⟩,
  ⟨[(1, 3)], 2, [39, 45], [[38, 39, 43], [43, 44, 45]]⟩,
  ⟨[(3, 4)], 1, [36, 40], [[36, 39, 40]]⟩,
  ⟨[(1, 5)], 2, [33, 34], [[32, 33, 36], [32, 34, 37]]⟩,
  ⟨[(2, 5)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(3, 4)], 2, [0, 4], [[0, 2, 5], [4, 5, 45]]⟩,
  ⟨[(0, 4), (2, 5)], 2, [27, 35], [[26, 27, 41], [34, 35, 41]]⟩,
  ⟨[(2, 5)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(1, 5)], 2, [6, 9], [[6, 7, 10], [9, 10, 40]]⟩,
  ⟨[(4, 6)], 1, [24, 25], [[24, 25, 27]]⟩,
  ⟨[(2, 6)], 2, [21, 22], [[21, 23, 25], [22, 23, 35]]⟩,
  ⟨[(3, 7)], 1, [30, 31], [[30, 31, 33]]⟩,
  ⟨[(3, 8)], 2, [18, 19], [[19, 20, 30], [18, 20, 22]]⟩,
  ⟨[(3, 8)], 1, [14, 15], [[14, 15, 31]]⟩,
  ⟨[(3, 9)], 2, [13, 16], [[13, 14, 17], [16, 17, 19]]⟩,
  ⟨[(3, 8), (4, 9)], 2, [8, 11], [[8, 9, 12], [11, 12, 15]]⟩,
  ⟨[(2, 5), (3, 8), (4, 9), (5, 8), (6, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 1124681, 4296091977, 585, 86321481, 8726857, 287648073, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [16], [], [13], [], [], [11, 13], [], [0], [], [], [0, 1], [], [2], [], [2, 3], [], [], [6], [], [], [8], [], [8, 10], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26], [2, 3, 5], [0, 1, 4], [], [0, 1, 2, 3, 4, 5, 7], [6, 8, 9, 10, 14, 15], [6, 9], [0, 1, 2, 3, 4, 5, 7, 19], [6, 8, 9, 10, 14, 15, 20], [6, 8, 9, 10, 14, 15, 20, 24, 26], [0, 1, 2, 3, 4, 5, 7, 11, 12, 13, 19, 21], [11, 12, 13], [8, 10, 14], [26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 24, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26], [16, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0805


open D0805
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0805
namespace Bench.D0806
namespace D0806
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 19), (1, 2), (1, 11), (1, 19), (2, 3), (2, 11), (2, 15), (3, 4), (3, 15), (4, 5), (4, 14), (4, 15), (4, 16), (5, 6), (5, 16), (5, 17), (6, 7), (6, 17), (7, 8), (7, 17), (7, 18), (8, 9), (8, 18), (9, 10), (9, 13), (9, 18), (10, 13), (10, 19), (11, 12), (11, 13), (11, 14), (11, 15), (11, 19), (12, 13), (12, 14), (12, 16), (12, 17), (13, 17), (13, 18), (13, 19), (14, 15), (14, 16), (16, 17), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [37, 38, 44], [[37, 38, 44]]⟩,
  ⟨[(0, 2)], 1, [36, 43], [[36, 37, 43]]⟩,
  ⟨[(2, 3)], 1, [30, 32], [[30, 32, 36]]⟩,
  ⟨[(1, 4)], 2, [31, 39], [[30, 31, 35], [35, 38, 39]]⟩,
  ⟨[(3, 4)], 1, [34, 41], [[31, 34, 41]]⟩,
  ⟨[(4, 5)], 1, [4, 5], [[4, 5, 34]]⟩,
  ⟨[(5, 6)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(1, 6)], 2, [8, 42], [[32, 33, 42], [7, 8, 33]]⟩,
  ⟨[(6, 7)], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[(6, 7)], 2, [9, 12], [[9, 10, 13], [12, 13, 42]]⟩,
  ⟨[(2, 7)], 2, [14], [[12, 14, 43]]⟩,
  ⟨[(0, 6)], 2, [11, 17], [[16, 17, 44], [11, 14, 16]]⟩,
  ⟨[(4, 7)], 1, [28, 29], [[28, 29, 41]]⟩,
  ⟨[], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(5, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(5, 7)], 1, [25, 26], [[25, 26, 28]]⟩,
  ⟨[(3, 7)], 2, [27, 45], [[26, 27, 40], [39, 40, 45]]⟩,
  ⟨[(7, 8)], 1, [23, 24], [[23, 24, 27]]⟩,
  ⟨[(7, 8)], 2, [20, 21], [[20, 22, 24], [21, 22, 45]]⟩,
  ⟨[(4, 8)], 2, [15, 18], [[15, 17, 19], [18, 19, 21]]⟩,
  ⟨[(0, 5), (2, 5), (3, 5), (4, 6), (5, 8), (6, 9), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 1073741841, 76843593, 4681, 265, 16969, 133705, 4491849, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [8], [], [19], [], [], [16], [], [], [14, 16], [], [], [12], [], [], [0], [], [0, 1], [], [], [2], [], [], [2, 4], [7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26], [14, 15, 16, 17, 18, 19], [18, 19], [8, 20], [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 25, 26], [14, 15, 16, 17, 18, 19, 24], [13, 14, 15, 16, 17, 18, 19, 24, 25], [11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6], [2, 4, 5], [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [14, 15, 16], [13], [11, 12], [0, 1, 3]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0806


open D0806
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0806
namespace Bench.D0811
namespace D0811
noncomputable def patch : Patch := ⟨11, 10, [(0, 1), (0, 10), (0, 15), (1, 2), (1, 15), (1, 18), (2, 3), (2, 11), (2, 18), (3, 4), (3, 11), (3, 13), (4, 5), (4, 13), (4, 19), (5, 6), (5, 17), (5, 19), (6, 7), (6, 17), (7, 8), (7, 12), (7, 17), (7, 20), (8, 9), (8, 12), (8, 16), (9, 10), (9, 16), (10, 15), (10, 16), (11, 13), (11, 14), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 20), (13, 14), (13, 19), (13, 20), (14, 15), (14, 18), (15, 16), (15, 18), (17, 19), (17, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [35, 36, 42], [[35, 36, 42]]⟩,
  ⟨[], 1, [43, 45], [[42, 43, 45]]⟩,
  ⟨[(2, 3)], 1, [32, 33], [[32, 33, 43]]⟩,
  ⟨[(0, 4)], 2, [31, 34], [[31, 32, 39], [34, 35, 39]]⟩,
  ⟨[(0, 4)], 1, [7, 8], [[7, 8, 33]]⟩,
  ⟨[(3, 5)], 2, [6, 11], [[6, 7, 10], [10, 11, 31]]⟩,
  ⟨[(2, 4), (3, 5)], 2, [3, 4], [[3, 5, 8], [4, 5, 45]]⟩,
  ⟨[(3, 5)], 1, [9, 13], [[9, 11, 13]]⟩,
  ⟨[], 1, [14, 40], [[13, 14, 40]]⟩,
  ⟨[(0, 6)], 2, [38, 48], [[40, 41, 48], [34, 38, 41]]⟩,
  ⟨[(1, 7)], 1, [37, 44], [[36, 37, 44]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 44]]⟩,
  ⟨[(8, 9)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(3, 8)], 2, [0], [[0, 2, 4]]⟩,
  ⟨[(1, 8)], 1, [46, 47], [[46, 47, 48]]⟩,
  ⟨[(0, 9)], 2, [12, 16], [[12, 14, 17], [16, 17, 46]]⟩,
  ⟨[(0, 8), (6, 9)], 2, [21, 22], [[22, 23, 47], [21, 23, 38]]⟩,
  ⟨[(6, 8)], 2, [15, 18], [[18, 19, 22], [15, 16, 19]]⟩,
  ⟨[(6, 8), (7, 9)], 2, [20, 26], [[20, 21, 25], [25, 26, 37]]⟩,
  ⟨[(3, 8)], 2, [24, 27], [[27, 28, 30], [24, 26, 28]]⟩,
  ⟨[(0, 1), (1, 4), (3, 5), (5, 6), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 2396745, 2121, 4294967433, 4, 68457033, 70217, 33, 16969, 8688201],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [], [], [11], [], [], [], [19], [], [21], [], [], [18], [], [], [], [8], [], [5], [], [], [4, 5], [], [], [2], [], [], [1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [0, 1], [21, 22], [], [19, 23], [4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 18], [4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 18, 21, 22, 24, 25], [4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [2, 3], [7], [21, 22, 24], [17, 18], [4, 5, 6, 8, 9, 10, 15, 17, 18], [11, 19, 20, 23, 26, 27], [19, 23, 26], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [11, 20], [8, 9], [4, 5, 6], [4, 5, 6, 8, 9, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0811


open D0811
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0811
namespace Bench.D1602
namespace D1602
noncomputable def patch : Patch := ⟨11, 8, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 11), (1, 17), (1, 18), (2, 3), (2, 17), (3, 4), (3, 14), (3, 17), (4, 5), (4, 13), (4, 14), (5, 6), (5, 13), (5, 16), (6, 7), (6, 16), (7, 8), (7, 12), (7, 16), (8, 9), (8, 12), (8, 15), (9, 10), (9, 15), (10, 15), (10, 18), (11, 12), (11, 13), (11, 14), (11, 15), (11, 16), (11, 17), (11, 18), (12, 15), (12, 16), (13, 14), (13, 16), (14, 17), (15, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [31, 32, 39], [[31, 32, 39]]⟩,
  ⟨[(1, 2)], 1, [35, 41], [[32, 35, 41]]⟩,
  ⟨[(1, 3)], 1, [13, 14], [[13, 14, 39]]⟩,
  ⟨[(1, 3)], 2, [9, 11], [[9, 10, 14], [10, 11, 41]]⟩,
  ⟨[(2, 4)], 1, [4, 5], [[4, 5, 35]]⟩,
  ⟨[(4, 5)], 1, [6, 36], [[4, 6, 36]]⟩,
  ⟨[], 1, [33, 42], [[33, 36, 42]]⟩,
  ⟨[], 1, [28, 29], [[28, 29, 42]]⟩,
  ⟨[], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(5, 7)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(1, 7)], 1, [12, 16], [[12, 13, 16]]⟩,
  ⟨[(0, 7)], 2, [17, 34], [[16, 17, 40], [31, 34, 40]]⟩,
  ⟨[(6, 7)], 2, [37, 38], [[30, 34, 38], [30, 33, 37]]⟩,
  ⟨[(2, 7), (4, 8)], 2, [3, 7], [[3, 5, 8], [7, 8, 11]]⟩,
  ⟨[(5, 8)], 1, [26, 27], [[26, 27, 28]]⟩,
  ⟨[(2, 8)], 2, [23, 24], [[23, 25, 27], [24, 25, 37]]⟩,
  ⟨[(4, 8)], 2, [20, 22], [[20, 21, 24], [21, 22, 38]]⟩,
  ⟨[(6, 8)], 2, [15, 18], [[15, 17, 19], [18, 19, 22]]⟩,
  ⟨[(0, 1), (1, 7), (2, 5), (4, 7), (5, 8), (6, 9), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 2396809, 8841, 1161, 34902665, 135817, 33, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [], [], [], [14], [], [7], [], [], [7, 8], [], [], [20], [], [13], [], [], [0], [], [], [0, 1], [], [2], [], [], [4], [4, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 3, 7, 8, 9, 11, 12, 13, 19, 20, 21, 22, 23, 24], [7, 8, 19, 20, 21, 22, 23, 24], [7, 8, 19, 21, 23], [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 24], [7, 8, 11, 12, 13, 19, 20, 21, 22, 23, 24], [19], [14, 18], [2, 5], [0, 1, 3], [20, 22], [11, 13], [7, 8, 21], [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1602


open D1602
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1602
namespace Bench.D1608
namespace D1608
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 16), (1, 18), (2, 3), (2, 16), (2, 17), (3, 4), (3, 17), (3, 19), (4, 5), (4, 14), (4, 19), (5, 6), (5, 11), (5, 14), (6, 7), (6, 11), (7, 8), (7, 11), (7, 12), (8, 9), (8, 12), (8, 13), (9, 10), (9, 13), (9, 15), (10, 15), (10, 18), (11, 12), (11, 14), (12, 13), (12, 14), (13, 14), (13, 15), (13, 16), (13, 17), (13, 19), (14, 19), (15, 16), (15, 18), (16, 17), (16, 18), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [6, 8, 10], [[6, 8, 10]]⟩,
  ⟨[], 1, [11, 45], [[10, 11, 45]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 45]]⟩,
  ⟨[(1, 4)], 2, [7, 37], [[7, 8, 43], [37, 38, 43]]⟩,
  ⟨[], 1, [36, 41], [[36, 37, 41]]⟩,
  ⟨[(3, 5)], 1, [3, 4], [[3, 4, 7]]⟩,
  ⟨[(3, 5)], 2, [5, 42], [[4, 5, 44], [41, 42, 44]]⟩,
  ⟨[(5, 6)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [30], [[1, 2, 30]]⟩,
  ⟨[(5, 6)], 2, [29], [[29, 30, 42]]⟩,
  ⟨[(2, 6)], 1, [9, 14], [[9, 11, 14]]⟩,
  ⟨[(1, 6)], 2, [13, 35], [[35, 39, 40], [13, 14, 40]]⟩,
  ⟨[(2, 6), (4, 7)], 2, [26, 27], [[26, 28, 29], [27, 28, 36]]⟩,
  ⟨[(2, 7)], 1, [12, 17], [[12, 13, 17]]⟩,
  ⟨[], 1, [16, 32], [[16, 17, 32]]⟩,
  ⟨[(4, 8)], 2, [31, 33], [[33, 34, 35], [31, 32, 34]]⟩,
  ⟨[(2, 8)], 2, [23, 24], [[24, 25, 33], [23, 25, 27]]⟩,
  ⟨[(2, 8)], 2, [20, 21], [[20, 22, 24], [21, 22, 31]]⟩,
  ⟨[(4, 8)], 2, [15, 18], [[18, 19, 21], [15, 16, 19]]⟩,
  ⟨[(0, 5), (1, 3), (2, 5), (4, 7), (5, 8), (6, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[70217, 4493897, 34902601, 8777, 278172233, 17, 265, 4, 2121],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [17], [], [20], [], [], [26], [], [], [], [14], [], [], [9], [], [1], [], [0, 1], [], [], [2], [], [], [5], [], [10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 3], [8, 9], [2, 4], [0, 1, 3, 7, 8, 9], [0, 1, 2, 3, 4, 6, 7, 8, 9], [5, 11], [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 13, 14, 20, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 13, 14, 24, 25, 26], [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 13, 14], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [20, 22], [17, 18], [25, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1608


open D1608
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1608
namespace Bench.D1623
namespace D1623
noncomputable def patch : Patch := ⟨11, 10, [(0, 1), (0, 10), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 19), (3, 4), (3, 11), (3, 17), (3, 19), (4, 5), (4, 16), (4, 17), (5, 6), (5, 16), (6, 7), (6, 15), (6, 16), (7, 8), (7, 11), (7, 14), (7, 15), (8, 9), (8, 14), (9, 10), (9, 13), (9, 14), (9, 18), (10, 18), (10, 20), (11, 12), (11, 13), (11, 14), (11, 15), (11, 17), (11, 19), (12, 13), (12, 18), (12, 19), (12, 20), (13, 14), (13, 18), (15, 16), (15, 17), (16, 17), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [39, 41, 47], [[39, 41, 47]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 47]]⟩,
  ⟨[(2, 3)], 1, [26, 29], [[26, 29, 30]]⟩,
  ⟨[(0, 3)], 2, [27, 38], [[38, 39, 43], [27, 29, 43]]⟩,
  ⟨[(1, 4)], 1, [40, 48], [[40, 41, 48]]⟩,
  ⟨[(1, 5)], 2, [33, 37], [[32, 37, 40], [32, 33, 38]]⟩,
  ⟨[(3, 5)], 2, [28, 34], [[33, 34, 42], [27, 28, 42]]⟩,
  ⟨[(1, 5)], 1, [4, 5], [[4, 5, 48]]⟩,
  ⟨[(5, 6)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(3, 6)], 2, [6, 9], [[6, 7, 11], [9, 11, 37]]⟩,
  ⟨[(2, 7)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(5, 6)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(1, 6)], 1, [21, 22], [[21, 22, 34]]⟩,
  ⟨[(6, 7)], 1, [23, 35], [[21, 23, 35]]⟩,
  ⟨[(2, 7)], 2, [10, 45], [[35, 36, 45], [9, 10, 36]]⟩,
  ⟨[(4, 7), (6, 8)], 2, [20, 24], [[24, 25, 28], [20, 22, 25]]⟩,
  ⟨[(4, 8)], 1, [8, 14], [[8, 10, 14]]⟩,
  ⟨[(6, 8)], 2, [13, 44], [[44, 45, 46], [13, 14, 46]]⟩,
  ⟨[(2, 8)], 2, [17, 19], [[17, 18, 23], [18, 19, 44]]⟩,
  ⟨[(2, 8)], 2, [12, 15], [[15, 16, 19], [12, 13, 16]]⟩,
  ⟨[(0, 1), (1, 3), (2, 5), (3, 6), (4, 8), (5, 9), (6, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 4294967881, 152211785, 4362569, 299337, 8521, 1097, 554864969, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [], [], [], [13], [], [17], [], [], [], [15, 17], [], [], [6], [], [1], [], [], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11], [], [2], [], [8], [], [], [7, 8], [], [26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 20], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12], [0, 1, 3, 4, 5, 6, 9, 10], [10], [15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 20, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 20, 22, 24, 25], [15, 16, 17, 21], [13, 15, 16, 17, 18, 21, 23], [7, 8, 20], [25], [0, 1, 3], [0, 1, 3, 4, 5, 6], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28], [13, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1623


open D1623
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1623
namespace Bench.D1624
namespace D1624
noncomputable def patch : Patch := ⟨11, 10, [(0, 1), (0, 10), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 18), (2, 19), (3, 4), (3, 17), (3, 18), (4, 5), (4, 16), (4, 17), (5, 6), (5, 16), (6, 7), (6, 12), (6, 13), (6, 16), (7, 8), (7, 13), (7, 14), (8, 9), (8, 14), (9, 10), (9, 11), (9, 14), (10, 11), (10, 12), (10, 20), (11, 12), (11, 13), (11, 14), (12, 13), (12, 15), (12, 16), (12, 19), (12, 20), (13, 14), (15, 16), (15, 17), (15, 18), (15, 19), (16, 17), (17, 18), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [43, 44, 47], [[43, 44, 47]]⟩,
  ⟨[(1, 2)], 1, [36, 38], [[36, 38, 44]]⟩,
  ⟨[(0, 3)], 1, [42, 46], [[42, 43, 46]]⟩,
  ⟨[(2, 4)], 2, [37, 45], [[41, 42, 45], [36, 37, 41]]⟩,
  ⟨[(1, 4)], 1, [7, 8], [[7, 8, 47]]⟩,
  ⟨[(2, 5)], 2, [6, 10], [[10, 11, 46], [6, 7, 11]]⟩,
  ⟨[(0, 5)], 1, [39, 48], [[38, 39, 48]]⟩,
  ⟨[(2, 5)], 2, [3, 5], [[3, 4, 8], [4, 5, 48]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(2, 6)], 2, [30], [[30, 31, 39]]⟩,
  ⟨[], 1, [29, 32], [[29, 30, 32]]⟩,
  ⟨[], 1, [33, 35], [[32, 33, 35]]⟩,
  ⟨[(6, 8)], 1, [26, 27], [[26, 27, 29]]⟩,
  ⟨[(7, 8)], 2, [28, 40], [[33, 34, 40], [27, 28, 34]]⟩,
  ⟨[(3, 8), (6, 9)], 2, [19, 20], [[18, 19, 35], [18, 20, 37]]⟩,
  ⟨[(0, 8), (1, 9)], 2, [9, 13], [[13, 14, 45], [9, 10, 14]]⟩,
  ⟨[(1, 8)], 2, [12, 15], [[12, 13, 16], [15, 16, 20]]⟩,
  ⟨[(6, 9)], 1, [22, 23], [[22, 23, 40]]⟩,
  ⟨[(3, 9)], 2, [21, 24], [[24, 25, 28], [21, 23, 25]]⟩,
  ⟨[(0, 9), (3, 10)], 2, [17], [[17, 19, 22]]⟩,
  ⟨[(0, 2), (1, 5), (2, 4), (3, 5), (4, 8), (5, 6), (6, 9), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[153260617, 299593, 561737, 8557129, 68719776329, 8777, 1097, 137, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [], [], [], [17], [], [], [18], [], [], [22], [], [], [7], [], [4], [], [], [], [4, 5], [], [0], [], [], [2], [], [], [1, 2], [12], [0, 1, 2, 3, 8, 10, 11, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [0, 1, 2, 3, 8, 10, 11, 13], [0, 1, 2, 3, 10, 11], [1, 2, 11], [8], [], [4, 5, 9], [4, 5, 6, 7, 9, 18, 21, 22, 23, 24, 25, 26, 27, 28], [4, 5, 6, 7, 9, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [0, 3], [4, 5, 9, 25], [4, 5, 6, 7, 9, 24, 25], [4, 5, 6, 7, 9, 21, 22, 24, 25, 26], [4, 5, 6, 7, 9, 18, 21, 22, 23, 24, 25, 26, 28], [6, 7], [21, 22], [18, 23], [17, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1624


open D1624
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1624
noncomputable def D0352seed1_0 := weave 16 Bench.D0352.init Bench.D0805.init
noncomputable def D0352seed1_1 := weave 16 Bench.D0806.init Bench.D0811.init
noncomputable def D0352seed1_2 := weave 16 Bench.D1602.init Bench.D1608.init
noncomputable def D0352seed1_3 := weave 16 Bench.D1623.init Bench.D1624.init
noncomputable def D0352seed2_0 := weave 17 D0352seed1_0 D0352seed1_1
noncomputable def D0352seed2_1 := weave 17 D0352seed1_2 D0352seed1_3
noncomputable def D0352seed3_0 := weave 18 D0352seed2_0 D0352seed2_1
theorem D0352v0 : Verified Wide11x3.dims Wide11x3.wires D0352seed3_0 0 D0352seed3_0 := start _ _ _
theorem D0352ck6 : checkChunk Wide11x3.dims Wide11x3.wires (validMask Wide11x3.dims) 6 D0352seed3_0 = true := by decide +kernel
theorem D0352v6 : Verified Wide11x3.dims Wide11x3.wires D0352seed3_0 6 (validMask Wide11x3.dims) := chunk_verified (n:=6) Wide11x3.good Wide11x3.perm D0352v0 D0352ck6
theorem D0352split3_0 : Full Wide11x2.dims Wide11x2.wires D0352seed2_0 6 ∧ Full Wide11x2.dims Wide11x2.wires D0352seed2_1 6 :=
  split_batch (n:=18) Wide11x2.good Wide11x3.good Wide11x3.mapped rfl D0352v6
theorem D0352split2_0 : Full Wide11x1.dims Wide11x1.wires D0352seed1_0 6 ∧ Full Wide11x1.dims Wide11x1.wires D0352seed1_1 6 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0352split3_0.1
theorem D0352split2_1 : Full Wide11x1.dims Wide11x1.wires D0352seed1_2 6 ∧ Full Wide11x1.dims Wide11x1.wires D0352seed1_3 6 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D0352split3_0.2
theorem D0352split1_0 : Full gs net Bench.D0352.init 6 ∧ Full gs net Bench.D0805.init 6 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0352split2_0.1
theorem D0352split1_1 : Full gs net Bench.D0806.init 6 ∧ Full gs net Bench.D0811.init 6 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0352split2_0.2
theorem D0352split1_2 : Full gs net Bench.D1602.init 6 ∧ Full gs net Bench.D1608.init 6 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0352split2_1.1
theorem D0352split1_3 : Full gs net Bench.D1623.init 6 ∧ Full gs net Bench.D1624.init 6 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D0352split2_1.2
theorem Bench.D0352.result : Certified Bench.D0352.D0352.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0352.program_ok routing D0352split1_0.1
#print axioms Bench.D0352.result
theorem Bench.D0805.result : Certified Bench.D0805.D0805.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0805.program_ok routing D0352split1_0.2
#print axioms Bench.D0805.result
theorem Bench.D0806.result : Certified Bench.D0806.D0806.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0806.program_ok routing D0352split1_1.1
#print axioms Bench.D0806.result
theorem Bench.D0811.result : Certified Bench.D0811.D0811.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0811.program_ok routing D0352split1_1.2
#print axioms Bench.D0811.result
theorem Bench.D1602.result : Certified Bench.D1602.D1602.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1602.program_ok routing D0352split1_2.1
#print axioms Bench.D1602.result
theorem Bench.D1608.result : Certified Bench.D1608.D1608.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1608.program_ok routing D0352split1_2.2
#print axioms Bench.D1608.result
theorem Bench.D1623.result : Certified Bench.D1623.D1623.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1623.program_ok routing D0352split1_3.1
#print axioms Bench.D1623.result
theorem Bench.D1624.result : Certified Bench.D1624.D1624.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1624.program_ok routing D0352split1_3.2
#print axioms Bench.D1624.result
