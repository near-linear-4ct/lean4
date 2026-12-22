import Wide11x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires11 Routes11
namespace Bench.D1691
namespace D1691
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 16), (2, 18), (3, 4), (3, 16), (4, 5), (4, 11), (4, 14), (4, 16), (5, 6), (5, 14), (6, 7), (6, 14), (6, 17), (7, 8), (7, 17), (8, 9), (8, 15), (8, 17), (9, 10), (9, 15), (10, 15), (10, 19), (11, 12), (11, 13), (11, 14), (11, 16), (12, 13), (12, 15), (12, 16), (12, 18), (13, 14), (13, 15), (13, 17), (14, 17), (15, 17), (15, 18), (15, 19), (16, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 36, 42], [[34, 36, 42]]⟩,
  ⟨[(0, 2)], 1, [33, 38], [[33, 34, 38]]⟩,
  ⟨[(2, 3)], 1, [29, 30], [[29, 30, 33]]⟩,
  ⟨[(1, 4)], 2, [32, 44], [[29, 32, 35], [35, 36, 44]]⟩,
  ⟨[(1, 4)], 1, [31, 37], [[30, 31, 37]]⟩,
  ⟨[(2, 4)], 2, [40, 41], [[37, 39, 40], [38, 39, 41]]⟩,
  ⟨[(2, 4), (3, 5)], 2, [13, 14], [[12, 13, 31], [12, 14, 32]]⟩,
  ⟨[(1, 5)], 1, [7, 8], [[7, 8, 44]]⟩,
  ⟨[(0, 6)], 1, [43, 45], [[42, 43, 45]]⟩,
  ⟨[(0, 6)], 2, [3, 5], [[3, 4, 8], [4, 5, 45]]⟩,
  ⟨[(0, 7)], 1, [27, 28], [[27, 28, 43]]⟩,
  ⟨[], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(0, 7)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 7)], 1, [18, 19], [[18, 19, 40]]⟩,
  ⟨[(4, 8)], 2, [11, 15], [[11, 13, 16], [15, 16, 18]]⟩,
  ⟨[(1, 7), (5, 8)], 2, [6, 9], [[9, 10, 14], [6, 7, 10]]⟩,
  ⟨[(3, 8)], 1, [23, 24], [[23, 24, 41]]⟩,
  ⟨[(0, 9)], 2, [22, 25], [[22, 23, 26], [25, 26, 27]]⟩,
  ⟨[(0, 8), (4, 9)], 2, [17, 20], [[17, 19, 21], [20, 21, 24]]⟩,
  ⟨[(0, 2), (1, 6), (2, 7), (4, 6), (6, 8), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 536875593, 1073746505, 8777, 9603657, 137, 559689, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [10], [], [], [13], [], [6], [], [], [], [5, 6], [], [7], [], [7, 8], [], [], [0], [], [], [0, 1], [], [2], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [17], [5, 6, 18], [24], [0, 1, 4, 7, 8, 9, 17, 19, 20, 21, 24, 25], [5, 6, 18, 22], [5, 6, 13, 16, 18, 22, 23], [17, 21], [0, 1, 4, 7, 8, 9, 17, 19, 20, 21], [7, 8, 9, 17, 19, 21], [7, 8, 9], [0, 1, 4], [0, 1, 4, 5, 6, 7, 8, 9, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [13, 16], [10, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1691


open D1691
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1691
namespace Bench.D1800
namespace D1800
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 17), (1, 18), (1, 19), (2, 3), (2, 14), (2, 19), (3, 4), (3, 12), (3, 14), (4, 5), (4, 12), (5, 6), (5, 12), (5, 16), (6, 7), (6, 13), (6, 16), (7, 8), (7, 13), (8, 9), (8, 13), (8, 15), (9, 10), (9, 15), (10, 15), (10, 17), (11, 14), (11, 15), (11, 16), (11, 18), (11, 19), (12, 14), (12, 16), (13, 15), (13, 16), (14, 16), (14, 19), (15, 16), (15, 17), (15, 18), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 29], [[1, 2, 29]]⟩,
  ⟨[(0, 1)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[], 1, [5, 44], [[4, 5, 44]]⟩,
  ⟨[(0, 2)], 2, [28, 43], [[42, 43, 44], [28, 29, 42]]⟩,
  ⟨[(0, 3)], 1, [6, 45], [[5, 6, 45]]⟩,
  ⟨[(0, 3)], 2, [31, 34], [[31, 33, 43], [33, 34, 45]]⟩,
  ⟨[(0, 4)], 1, [3, 9], [[3, 6, 9]]⟩,
  ⟨[(0, 4)], 2, [8, 30], [[8, 9, 40], [30, 34, 40]]⟩,
  ⟨[(3, 4)], 2, [39, 41], [[31, 32, 41], [30, 32, 39]]⟩,
  ⟨[(4, 5)], 1, [35, 36], [[35, 36, 39]]⟩,
  ⟨[(3, 6)], 2, [7, 11], [[7, 8, 12], [11, 12, 35]]⟩,
  ⟨[(3, 6)], 1, [16, 17], [[16, 17, 36]]⟩,
  ⟨[], 1, [15, 20], [[15, 17, 20]]⟩,
  ⟨[(4, 7)], 2, [19, 37], [[19, 20, 38], [37, 38, 41]]⟩,
  ⟨[(3, 7), (6, 8)], 2, [10, 13], [[10, 11, 14], [13, 14, 16]]⟩,
  ⟨[(3, 8)], 1, [18, 22], [[18, 19, 22]]⟩,
  ⟨[(6, 8)], 2, [21, 25], [[21, 22, 24], [24, 25, 37]]⟩,
  ⟨[(2, 8)], 2, [23, 26], [[26, 27, 28], [23, 25, 27]]⟩,
  ⟨[(0, 1), (2, 5), (3, 7), (4, 7), (5, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1073742089, 2185, 566409, 265, 35955849, 140425, 4, 33, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [25], [], [], [], [], [18], [], [], [11], [], [5], [], [5, 6], [], [], [], [9], [], [4], [], [2, 4], [], [], [1], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [5, 6, 10, 11, 12, 13, 15], [16, 17, 18, 20, 21], [16, 17, 18], [11, 12], [5, 6, 10], [2, 3, 4], [7, 9], [5, 6, 10, 11, 12, 13], [16, 18], [2, 3, 4, 7, 8, 9], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [24, 25], [21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1800


open D1800
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1800
namespace Bench.D1801
namespace D1801
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 12), (1, 2), (1, 11), (1, 12), (2, 3), (2, 11), (3, 4), (3, 11), (3, 13), (4, 5), (4, 13), (5, 6), (5, 13), (5, 14), (6, 7), (6, 14), (6, 19), (7, 8), (7, 19), (8, 9), (8, 17), (8, 18), (8, 19), (9, 10), (9, 16), (9, 17), (10, 12), (10, 16), (11, 12), (11, 13), (11, 14), (11, 15), (11, 16), (12, 16), (13, 14), (14, 15), (14, 18), (14, 19), (15, 16), (15, 17), (15, 18), (16, 17), (17, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [22, 23, 44], [[22, 23, 44]]⟩,
  ⟨[(1, 2)], 1, [24, 45], [[23, 24, 45]]⟩,
  ⟨[(1, 3)], 1, [41, 42], [[41, 42, 44]]⟩,
  ⟨[(1, 3)], 2, [37, 39], [[37, 38, 42], [38, 39, 45]]⟩,
  ⟨[(1, 4)], 1, [40, 43], [[40, 41, 43]]⟩,
  ⟨[(0, 4)], 2, [21, 26], [[21, 22, 27], [26, 27, 43]]⟩,
  ⟨[(0, 5)], 1, [33, 34], [[33, 34, 40]]⟩,
  ⟨[], 1, [30, 35], [[30, 34, 35]]⟩,
  ⟨[(0, 6)], 2, [25, 28], [[28, 29, 35], [25, 26, 29]]⟩,
  ⟨[(3, 6), (5, 7)], 2, [32], [[32, 33, 37]]⟩,
  ⟨[(5, 6)], 1, [2], [[1, 2, 28]]⟩,
  ⟨[(0, 5)], 2, [0, 4], [[4, 5, 30], [0, 2, 5]]⟩,
  ⟨[(1, 6)], 1, [17, 18], [[17, 18, 39]]⟩,
  ⟨[(0, 7)], 1, [31, 36], [[31, 32, 36]]⟩,
  ⟨[(6, 7)], 2, [13, 14], [[13, 15, 17], [14, 15, 36]]⟩,
  ⟨[(0, 7), (2, 8)], 2, [16, 19], [[19, 20, 24], [16, 18, 20]]⟩,
  ⟨[(2, 8)], 1, [11, 12], [[11, 12, 14]]⟩,
  ⟨[(6, 8)], 2, [8, 9], [[8, 10, 12], [9, 10, 31]]⟩,
  ⟨[(1, 8)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 5), (1, 8), (2, 9), (3, 8), (4, 6), (6, 7), (7, 9), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 4, 1097, 35145, 8589934609, 69806409, 4794697, 8989001, 272713],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [12], [], [0], [], [0, 1], [], [], [2], [], [2, 4], [], [], [7], [], [], [6], [], [], [], [5, 6], [], [], [19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [16], [11, 12], [0, 1, 3], [0, 1, 2, 3, 4, 8, 9], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [2, 4, 8], [0, 1, 2, 3, 4, 8, 9, 14], [5, 6, 7, 10, 23, 25], [7, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 22, 23, 25], [19, 20], [26], [5, 6, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1801


open D1801
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1801
namespace Bench.D1802
namespace D1802
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 19), (1, 2), (1, 12), (1, 19), (2, 3), (2, 12), (2, 17), (2, 18), (3, 4), (3, 15), (3, 18), (4, 5), (4, 11), (4, 15), (5, 6), (5, 11), (6, 7), (6, 11), (6, 16), (7, 8), (7, 16), (8, 9), (8, 13), (8, 16), (9, 10), (9, 13), (10, 13), (10, 19), (11, 15), (11, 16), (12, 13), (12, 17), (12, 19), (13, 14), (13, 16), (13, 17), (13, 19), (14, 15), (14, 16), (14, 17), (14, 18), (15, 16), (15, 18), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [39, 40, 43], [[39, 40, 43]]⟩,
  ⟨[(0, 2)], 1, [42, 44], [[39, 42, 44]]⟩,
  ⟨[(1, 3)], 1, [35, 36], [[35, 36, 40]]⟩,
  ⟨[(2, 4)], 2, [37, 45], [[41, 42, 45], [35, 37, 41]]⟩,
  ⟨[], 1, [8, 9], [[8, 9, 45]]⟩,
  ⟨[(1, 4)], 2, [6, 11], [[11, 12, 44], [6, 9, 12]]⟩,
  ⟨[(1, 4), (3, 5)], 2, [7, 32], [[32, 33, 37], [7, 8, 33]]⟩,
  ⟨[], 1, [34, 38], [[32, 34, 38]]⟩,
  ⟨[(4, 6)], 2, [3, 5], [[3, 4, 7], [4, 5, 34]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [29], [[1, 2, 29]]⟩,
  ⟨[(4, 6)], 2, [28], [[28, 29, 38]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 28]]⟩,
  ⟨[(2, 6)], 2, [23, 25], [[24, 25, 36], [23, 24, 27]]⟩,
  ⟨[(0, 7)], 1, [30, 31], [[30, 31, 43]]⟩,
  ⟨[(3, 8)], 2, [10, 14], [[10, 11, 15], [14, 15, 30]]⟩,
  ⟨[], 1, [13, 17], [[13, 14, 17]]⟩,
  ⟨[(3, 8)], 2, [16, 20], [[19, 20, 31], [16, 17, 19]]⟩,
  ⟨[(0, 8)], 2, [18, 21], [[18, 20, 22], [21, 22, 25]]⟩,
  ⟨[(0, 4), (1, 5), (2, 5), (3, 7), (4, 7), (5, 7), (6, 8), (7, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17481, 17, 19211337, 34378949705, 2121, 1123401, 265, 521, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [13], [], [14], [], [], [], [], [20], [], [], [5], [], [4], [], [3, 4], [], [], [0], [], [], [0, 1], [], [9], [9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [5, 6], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [14, 18], [13, 15], [], [0, 1, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 24, 26], [0, 1, 8, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 20, 21, 22, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 20, 24, 25, 26], [2, 3, 4, 5, 6, 7], [19, 20], [21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1802


open D1802
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1802
namespace Bench.D1803
namespace D1803
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 12), (1, 2), (1, 11), (1, 12), (2, 3), (2, 11), (3, 4), (3, 11), (3, 13), (4, 5), (4, 13), (5, 6), (5, 13), (5, 14), (6, 7), (6, 14), (6, 17), (7, 8), (7, 17), (8, 9), (8, 17), (8, 18), (9, 10), (9, 15), (9, 18), (9, 19), (10, 12), (10, 19), (11, 12), (11, 13), (11, 14), (11, 16), (12, 16), (12, 19), (13, 14), (14, 15), (14, 16), (14, 17), (14, 18), (15, 16), (15, 18), (15, 19), (16, 19), (17, 18)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [41, 43, 44], [[41, 43, 44]]⟩,
  ⟨[(1, 2)], 1, [25, 27], [[25, 27, 43]]⟩,
  ⟨[], 1, [24, 29], [[24, 27, 29]]⟩,
  ⟨[(1, 3)], 2, [28, 34], [[28, 29, 35], [34, 35, 44]]⟩,
  ⟨[(3, 4)], 1, [2], [[1, 2, 28]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(3, 4)], 2, [4, 33], [[4, 5, 30], [30, 33, 34]]⟩,
  ⟨[(0, 4)], 2, [32, 37], [[32, 33, 38], [37, 38, 41]]⟩,
  ⟨[(2, 4)], 2, [26, 40], [[37, 40, 42], [25, 26, 42]]⟩,
  ⟨[(4, 5)], 1, [21, 23], [[21, 23, 26]]⟩,
  ⟨[(4, 5)], 2, [22, 39], [[39, 40, 45], [22, 23, 45]]⟩,
  ⟨[(5, 6)], 1, [19, 20], [[19, 20, 22]]⟩,
  ⟨[(5, 6)], 2, [16, 17], [[16, 18, 20], [17, 18, 39]]⟩,
  ⟨[], 1, [13, 15], [[13, 15, 17]]⟩,
  ⟨[(2, 7)], 2, [14, 31], [[14, 15, 36], [31, 32, 36]]⟩,
  ⟨[(0, 8)], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(0, 8)], 2, [6, 10], [[6, 7, 9], [9, 10, 31]]⟩,
  ⟨[(7, 8)], 2, [8, 11], [[8, 10, 12], [11, 12, 14]]⟩,
  ⟨[(0, 3), (1, 3), (2, 7), (3, 8), (4, 9), (5, 7), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 4, 1097, 35145, 36251977, 8589934609, 272713, 8989001, 136915273],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [20], [], [4], [], [2, 4], [], [], [0], [], [0, 1], [], [], [7], [], [], [8], [], [8, 10], [], [], [], [13], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26], [24], [18, 20], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6], [], [18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 25, 26], [0, 1, 5], [7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 16], [7, 9], [7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [13, 15], [25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 25, 26], [8, 10, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1803


open D1803
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1803
namespace Bench.D1804
namespace D1804
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 15), (1, 2), (1, 11), (1, 15), (2, 3), (2, 11), (2, 19), (3, 4), (3, 19), (4, 5), (4, 18), (4, 19), (5, 6), (5, 16), (5, 18), (6, 7), (6, 16), (6, 17), (7, 8), (7, 14), (7, 17), (8, 9), (8, 12), (8, 14), (9, 10), (9, 12), (10, 12), (10, 15), (11, 12), (11, 13), (11, 15), (11, 16), (11, 18), (11, 19), (12, 13), (12, 14), (12, 15), (13, 14), (13, 16), (13, 17), (14, 17), (16, 17), (16, 18), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [40, 41, 43], [[40, 41, 43]]⟩,
  ⟨[(0, 2)], 1, [31, 33], [[31, 33, 40]]⟩,
  ⟨[(1, 3)], 1, [39, 42], [[39, 41, 42]]⟩,
  ⟨[(2, 4)], 2, [30, 37], [[36, 37, 39], [30, 31, 36]]⟩,
  ⟨[(3, 4)], 1, [32, 38], [[30, 32, 38]]⟩,
  ⟨[], 1, [28, 29], [[28, 29, 38]]⟩,
  ⟨[], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(4, 5)], 2, [0, 4], [[0, 2, 5], [4, 5, 32]]⟩,
  ⟨[(3, 6)], 1, [24, 25], [[24, 25, 37]]⟩,
  ⟨[(4, 7)], 2, [23, 26], [[23, 24, 27], [26, 27, 28]]⟩,
  ⟨[(2, 6), (4, 7)], 2, [20, 22], [[21, 22, 42], [20, 21, 25]]⟩,
  ⟨[(0, 6)], 2, [17, 18], [[18, 19, 43], [17, 19, 22]]⟩,
  ⟨[(1, 7)], 1, [34, 44], [[33, 34, 44]]⟩,
  ⟨[(1, 7)], 2, [14, 16], [[15, 16, 44], [14, 15, 18]]⟩,
  ⟨[(1, 8)], 1, [35, 45], [[34, 35, 45]]⟩,
  ⟨[(3, 9)], 2, [3, 8], [[7, 8, 35], [3, 4, 7]]⟩,
  ⟨[(1, 8), (3, 9)], 2, [11, 13], [[11, 12, 16], [12, 13, 45]]⟩,
  ⟨[(3, 8)], 2, [6, 9], [[6, 8, 10], [9, 10, 13]]⟩,
  ⟨[(0, 5), (2, 8), (3, 9), (4, 9), (5, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 17975881, 2147483665, 2247241, 4, 35401, 543305, 4681, 265],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [17], [], [5], [], [], [0], [], [], [0, 1], [], [], [2], [], [8], [], [], [], [11], [], [], [13], [], [14], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 22, 23, 24, 25, 26], [], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 9], [0, 1, 3, 4, 5, 6], [4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 22, 24, 25, 26], [13, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 9, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 25, 26], [11, 12], [8, 10], [2, 7], [0, 1, 3]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1804


open D1804
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1804
namespace Bench.D2639
namespace D2639
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 18), (1, 2), (1, 14), (1, 18), (2, 3), (2, 14), (3, 4), (3, 14), (3, 15), (4, 5), (4, 15), (5, 6), (5, 15), (5, 16), (6, 7), (6, 13), (6, 16), (6, 19), (7, 8), (7, 17), (7, 19), (8, 9), (8, 17), (9, 10), (9, 11), (9, 17), (10, 11), (10, 18), (11, 12), (11, 14), (11, 17), (11, 18), (12, 13), (12, 14), (12, 17), (12, 19), (13, 14), (13, 16), (13, 19), (14, 15), (14, 16), (14, 18), (15, 16), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [25, 26, 28], [[25, 26, 28]]⟩,
  ⟨[], 1, [29, 33], [[28, 29, 33]]⟩,
  ⟨[], 1, [31, 43], [[31, 33, 43]]⟩,
  ⟨[(1, 4)], 1, [27, 32], [[26, 27, 32]]⟩,
  ⟨[(3, 4)], 2, [35, 36], [[30, 32, 36], [30, 31, 35]]⟩,
  ⟨[], 1, [37, 45], [[36, 37, 45]]⟩,
  ⟨[(4, 6)], 2, [38, 40], [[34, 35, 38], [34, 37, 40]]⟩,
  ⟨[], 1, [17, 19], [[17, 19, 40]]⟩,
  ⟨[(4, 6)], 2, [16, 21], [[16, 19, 22], [21, 22, 45]]⟩,
  ⟨[(2, 7)], 1, [2], [[1, 2, 29]]⟩,
  ⟨[(1, 6)], 2, [0, 4], [[0, 2, 5], [4, 5, 43]]⟩,
  ⟨[(4, 6), (5, 7)], 2, [18, 42], [[17, 18, 39], [38, 39, 42]]⟩,
  ⟨[(6, 7)], 1, [13, 15], [[13, 15, 18]]⟩,
  ⟨[(6, 7)], 2, [14, 41], [[14, 15, 44], [41, 42, 44]]⟩,
  ⟨[(2, 7), (3, 8)], 2, [20, 23], [[20, 21, 24], [23, 24, 27]]⟩,
  ⟨[(2, 8)], 1, [11, 12], [[11, 12, 14]]⟩,
  ⟨[(3, 8)], 2, [8, 9], [[9, 10, 41], [8, 10, 12]]⟩,
  ⟨[(5, 8)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 4), (1, 8), (2, 9), (3, 5), (4, 5), (5, 6), (6, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[76622153, 1150363977, 141641, 17, 1097, 35145, 2173257, 4, 534857],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [12], [], [0], [], [0, 1], [], [], [3], [], [3, 4], [], [], [], [9], [], [], [], [15], [], [5], [], [], [5, 6], [26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23], [5, 6, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [5, 6, 15, 16, 17, 19, 20, 21, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 23], [5, 6, 21, 23], [5, 6, 15, 16, 20, 21, 23], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11], [9, 10], [17], [0, 1, 2], [0, 1, 2, 3, 4, 7, 8], [12, 13], [3, 4, 7], [15, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2639


open D2639
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2639
namespace Bench.D2640
namespace D2640
noncomputable def patch : Patch := ⟨11, 9, [(0, 1), (0, 10), (0, 17), (1, 2), (1, 17), (1, 18), (2, 3), (2, 18), (3, 4), (3, 12), (3, 18), (4, 5), (4, 12), (5, 6), (5, 11), (5, 12), (6, 7), (6, 11), (7, 8), (7, 11), (7, 14), (8, 9), (8, 13), (8, 14), (9, 10), (9, 13), (9, 16), (9, 19), (10, 17), (10, 19), (11, 12), (11, 14), (12, 13), (12, 14), (12, 15), (12, 16), (12, 18), (13, 14), (13, 16), (15, 16), (15, 17), (15, 18), (15, 19), (16, 19), (17, 18), (17, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 28], [[1, 2, 28]]⟩,
  ⟨[(0, 1)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[], 1, [5, 44], [[4, 5, 44]]⟩,
  ⟨[], 1, [40, 41], [[40, 41, 44]]⟩,
  ⟨[(0, 4)], 2, [29, 42], [[40, 42, 45], [28, 29, 45]]⟩,
  ⟨[], 1, [39, 43], [[39, 42, 43]]⟩,
  ⟨[(0, 5)], 2, [35, 36], [[34, 36, 41], [34, 35, 39]]⟩,
  ⟨[(0, 4), (3, 5)], 2, [24, 26], [[26, 27, 43], [24, 27, 29]]⟩,
  ⟨[(0, 4)], 2, [25, 32], [[25, 26, 38], [32, 35, 38]]⟩,
  ⟨[(4, 5)], 1, [21, 22], [[21, 22, 25]]⟩,
  ⟨[(4, 5)], 2, [23, 33], [[22, 23, 37], [32, 33, 37]]⟩,
  ⟨[(3, 6)], 1, [9, 10], [[9, 10, 36]]⟩,
  ⟨[(2, 6)], 2, [3, 6], [[6, 7, 10], [3, 5, 7]]⟩,
  ⟨[(5, 7)], 1, [18, 20], [[18, 20, 23]]⟩,
  ⟨[(3, 7)], 2, [19, 30], [[19, 20, 31], [30, 31, 33]]⟩,
  ⟨[(7, 8)], 1, [16, 17], [[16, 17, 19]]⟩,
  ⟨[(7, 8)], 2, [13, 15], [[13, 14, 17], [14, 15, 30]]⟩,
  ⟨[(2, 8)], 2, [8, 11], [[8, 9, 12], [11, 12, 15]]⟩,
  ⟨[(0, 1), (1, 6), (2, 5), (3, 8), (4, 9), (6, 7), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 585, 4532553, 1124681, 17179869769, 69544265, 4, 33, 136653129],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [25], [], [], [9], [], [], [8, 9], [], [0], [], [], [0, 1], [], [2], [], [2, 4], [], [], [], [7], [], [13], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [17], [0, 1, 3], [2, 4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12], [0, 1, 2, 3, 4, 5, 6], [], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15], [8, 9, 10], [7, 11], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 19], [8, 9, 10, 18, 23, 24, 25], [8, 9, 10, 18], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 19, 20], [16], [24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2640


open D2640
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2640
noncomputable def D1691seed1_0 := weave 16 Bench.D1691.init Bench.D1800.init
noncomputable def D1691seed1_1 := weave 16 Bench.D1801.init Bench.D1802.init
noncomputable def D1691seed1_2 := weave 16 Bench.D1803.init Bench.D1804.init
noncomputable def D1691seed1_3 := weave 16 Bench.D2639.init Bench.D2640.init
noncomputable def D1691seed2_0 := weave 17 D1691seed1_0 D1691seed1_1
noncomputable def D1691seed2_1 := weave 17 D1691seed1_2 D1691seed1_3
noncomputable def D1691seed3_0 := weave 18 D1691seed2_0 D1691seed2_1
theorem D1691v0 : Verified Wide11x3.dims Wide11x3.wires D1691seed3_0 0 D1691seed3_0 := start _ _ _
theorem D1691ck6 : checkChunk Wide11x3.dims Wide11x3.wires (validMask Wide11x3.dims) 6 D1691seed3_0 = true := by decide +kernel
theorem D1691v6 : Verified Wide11x3.dims Wide11x3.wires D1691seed3_0 6 (validMask Wide11x3.dims) := chunk_verified (n:=6) Wide11x3.good Wide11x3.perm D1691v0 D1691ck6
theorem D1691split3_0 : Full Wide11x2.dims Wide11x2.wires D1691seed2_0 6 ∧ Full Wide11x2.dims Wide11x2.wires D1691seed2_1 6 :=
  split_batch (n:=18) Wide11x2.good Wide11x3.good Wide11x3.mapped rfl D1691v6
theorem D1691split2_0 : Full Wide11x1.dims Wide11x1.wires D1691seed1_0 6 ∧ Full Wide11x1.dims Wide11x1.wires D1691seed1_1 6 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D1691split3_0.1
theorem D1691split2_1 : Full Wide11x1.dims Wide11x1.wires D1691seed1_2 6 ∧ Full Wide11x1.dims Wide11x1.wires D1691seed1_3 6 :=
  split_batch (n:=17) Wide11x1.good Wide11x2.good Wide11x2.mapped rfl D1691split3_0.2
theorem D1691split1_0 : Full gs net Bench.D1691.init 6 ∧ Full gs net Bench.D1800.init 6 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D1691split2_0.1
theorem D1691split1_1 : Full gs net Bench.D1801.init 6 ∧ Full gs net Bench.D1802.init 6 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D1691split2_0.2
theorem D1691split1_2 : Full gs net Bench.D1803.init 6 ∧ Full gs net Bench.D1804.init 6 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D1691split2_1.1
theorem D1691split1_3 : Full gs net Bench.D2639.init 6 ∧ Full gs net Bench.D2640.init 6 :=
  split_batch (n:=16) routing.layout Wide11x1.good Wide11x1.mapped rfl D1691split2_1.2
theorem Bench.D1691.result : Certified Bench.D1691.D1691.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1691.program_ok routing D1691split1_0.1
#print axioms Bench.D1691.result
theorem Bench.D1800.result : Certified Bench.D1800.D1800.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1800.program_ok routing D1691split1_0.2
#print axioms Bench.D1800.result
theorem Bench.D1801.result : Certified Bench.D1801.D1801.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1801.program_ok routing D1691split1_1.1
#print axioms Bench.D1801.result
theorem Bench.D1802.result : Certified Bench.D1802.D1802.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1802.program_ok routing D1691split1_1.2
#print axioms Bench.D1802.result
theorem Bench.D1803.result : Certified Bench.D1803.D1803.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1803.program_ok routing D1691split1_2.1
#print axioms Bench.D1803.result
theorem Bench.D1804.result : Certified Bench.D1804.D1804.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1804.program_ok routing D1691split1_2.2
#print axioms Bench.D1804.result
theorem Bench.D2639.result : Certified Bench.D2639.D2639.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2639.program_ok routing D1691split1_3.1
#print axioms Bench.D2639.result
theorem Bench.D2640.result : Certified Bench.D2640.D2640.patch 6 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2640.program_ok routing D1691split1_3.2
#print axioms Bench.D2640.result
