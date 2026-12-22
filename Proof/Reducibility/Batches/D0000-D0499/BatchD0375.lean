import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D0375
namespace D0375
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 14), (1, 17), (1, 20), (2, 3), (2, 17), (3, 4), (3, 15), (3, 17), (4, 5), (4, 13), (4, 15), (5, 6), (5, 12), (5, 13), (6, 7), (6, 12), (6, 16), (7, 8), (7, 16), (8, 9), (8, 16), (8, 18), (9, 10), (9, 18), (9, 19), (10, 11), (10, 19), (11, 19), (11, 20), (12, 13), (12, 16), (12, 18), (13, 14), (13, 15), (13, 18), (13, 19), (14, 15), (14, 17), (14, 19), (14, 20), (15, 17), (16, 18), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 5, 41], [[4, 5, 41]]⟩,
  ⟨[], 1, [40, 44], [[40, 41, 44]]⟩,
  ⟨[], 1, [10, 11], [[10, 11, 44]]⟩,
  ⟨[(1, 3)], 2, [3, 7], [[7, 8, 11], [3, 5, 8]]⟩,
  ⟨[(2, 4)], 1, [36, 37], [[36, 37, 40]]⟩,
  ⟨[(4, 5)], 1, [39, 42], [[36, 39, 42]]⟩,
  ⟨[(0, 5)], 2, [6, 47], [[4, 6, 43], [42, 43, 47]]⟩,
  ⟨[(1, 5), (4, 6)], 2, [9, 13], [[9, 10, 14], [13, 14, 37]]⟩,
  ⟨[], 1, [12, 17], [[12, 13, 17]]⟩,
  ⟨[], 1, [16, 33], [[16, 17, 33]]⟩,
  ⟨[(0, 7)], 2, [35, 46], [[33, 35, 38], [38, 39, 46]]⟩,
  ⟨[(1, 8)], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [32], [[1, 2, 32]]⟩,
  ⟨[(4, 8)], 2, [31], [[31, 32, 47]]⟩,
  ⟨[(7, 8)], 1, [34, 45], [[34, 35, 45]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 45]]⟩,
  ⟨[(1, 9)], 2, [23, 28], [[23, 25, 27], [27, 28, 46]]⟩,
  ⟨[(7, 9)], 2, [26, 29], [[29, 30, 31], [26, 28, 30]]⟩,
  ⟨[(0, 9), (8, 10)], 2, [15, 20], [[15, 16, 19], [19, 20, 34]]⟩,
  ⟨[(1, 9)], 2, [18, 21], [[21, 22, 24], [18, 20, 22]]⟩,
  ⟨[(0, 4), (1, 3), (3, 5), (4, 6), (6, 9), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[70281, 8841, 17, 1161, 1086089, 33, 35951241, 279220873, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [12], [], [24], [], [], [23, 24], [], [], [17], [], [], [16], [], [2], [], [], [1], [], [0, 1], [], [], [6], [], [], [5], [4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [15, 16], [2, 3], [0, 1, 2, 3, 8, 9], [17, 18, 22, 23, 24, 25, 26, 27], [17, 18], [0, 1, 2, 3, 8, 9, 13, 15, 16], [0, 1, 2, 3, 6, 7, 8, 9, 13, 14, 15, 16], [23, 24, 25, 26, 27], [27], [0, 1, 2, 3, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27], [12, 19], [23, 24, 25], [0, 1, 8], [6, 7], [0, 1, 2, 3, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0375


open D0375
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0375
namespace Bench.D0420
namespace D0420
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 18), (1, 19), (2, 3), (2, 16), (2, 18), (3, 4), (3, 16), (4, 5), (4, 13), (4, 16), (5, 6), (5, 12), (5, 13), (6, 7), (6, 12), (7, 8), (7, 12), (7, 15), (8, 9), (8, 15), (9, 10), (9, 15), (9, 17), (10, 11), (10, 17), (11, 17), (11, 19), (12, 13), (12, 15), (13, 14), (13, 15), (13, 16), (14, 15), (14, 16), (14, 17), (14, 18), (15, 17), (16, 18), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 30], [[1, 2, 30]]⟩,
  ⟨[], 1, [29, 43], [[29, 30, 43]]⟩,
  ⟨[], 1, [42, 44], [[42, 43, 44]]⟩,
  ⟨[(0, 2)], 2, [0, 4], [[4, 5, 44], [0, 2, 5]]⟩,
  ⟨[], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[], 1, [7, 41], [[7, 8, 41]]⟩,
  ⟨[(0, 4)], 2, [37, 38], [[37, 39, 41], [38, 39, 42]]⟩,
  ⟨[(4, 5)], 1, [33, 35], [[33, 35, 37]]⟩,
  ⟨[(4, 6)], 2, [34, 40], [[36, 38, 40], [33, 34, 36]]⟩,
  ⟨[(0, 6)], 1, [6, 10], [[6, 7, 10]]⟩,
  ⟨[(4, 6)], 2, [9, 12], [[9, 10, 13], [12, 13, 35]]⟩,
  ⟨[], 1, [11, 16], [[11, 12, 16]]⟩,
  ⟨[(5, 7)], 2, [15, 32], [[31, 32, 34], [15, 16, 31]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 32]]⟩,
  ⟨[(7, 9)], 2, [14, 17], [[17, 18, 20], [14, 15, 18]]⟩,
  ⟨[(7, 9)], 1, [19, 23], [[19, 21, 23]]⟩,
  ⟨[(0, 9)], 2, [22, 26], [[22, 23, 25], [25, 26, 40]]⟩,
  ⟨[(1, 9)], 2, [24, 27], [[27, 28, 29], [24, 26, 28]]⟩,
  ⟨[(0, 2), (1, 3), (2, 4), (3, 6), (4, 5), (5, 8), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[35401, 4681, 8589939273, 2247241, 137, 71977545, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [22], [], [], [20], [], [13], [], [], [11, 13], [], [], [10], [], [6], [], [5, 6], [], [], [4], [], [2, 4], [], [], [1], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [9, 10], [5, 6, 7], [], [5, 6, 7, 8, 9, 10], [11, 12, 13], [5, 6, 7, 8, 9, 10, 15], [11, 12, 13, 16], [2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15], [11, 12, 13, 16, 17, 19, 20], [2, 3, 4], [19, 20], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [21, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0420


open D0420
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0420
namespace Bench.D0450
namespace D0450
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 12), (1, 2), (1, 12), (1, 18), (2, 3), (2, 18), (2, 20), (3, 4), (3, 14), (3, 17), (3, 20), (4, 5), (4, 14), (5, 6), (5, 14), (5, 16), (6, 7), (6, 16), (7, 8), (7, 15), (7, 16), (8, 9), (8, 15), (9, 10), (9, 13), (9, 15), (10, 11), (10, 13), (11, 12), (11, 13), (12, 13), (12, 18), (12, 19), (13, 15), (13, 17), (13, 19), (14, 16), (14, 17), (15, 16), (15, 17), (16, 17), (17, 19), (17, 20), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [11, 12, 44], [[11, 12, 44]]⟩,
  ⟨[], 1, [43, 47], [[43, 44, 47]]⟩,
  ⟨[], 1, [45, 46], [[45, 46, 47]]⟩,
  ⟨[(1, 3)], 2, [6, 7], [[6, 8, 12], [7, 8, 46]]⟩,
  ⟨[(1, 4)], 1, [33, 34], [[33, 34, 45]]⟩,
  ⟨[(1, 5)], 2, [3, 4], [[3, 5, 7], [4, 5, 33]]⟩,
  ⟨[(1, 4), (2, 5)], 2, [32, 36], [[36, 37, 43], [32, 34, 37]]⟩,
  ⟨[(2, 5)], 1, [0, 2], [[0, 2, 4]]⟩,
  ⟨[], 1, [30], [[1, 2, 30]]⟩,
  ⟨[(4, 5)], 2, [31], [[30, 31, 32]]⟩,
  ⟨[(2, 5)], 1, [35, 41], [[35, 36, 41]]⟩,
  ⟨[(5, 6)], 1, [26, 27], [[26, 27, 35]]⟩,
  ⟨[(2, 7)], 2, [25, 28], [[25, 26, 29], [28, 29, 31]]⟩,
  ⟨[(5, 7)], 1, [40, 42], [[40, 41, 42]]⟩,
  ⟨[(0, 7)], 2, [10, 38], [[10, 11, 39], [38, 39, 42]]⟩,
  ⟨[(0, 8)], 1, [21, 22], [[21, 22, 40]]⟩,
  ⟨[(2, 9)], 2, [20, 23], [[20, 21, 24], [23, 24, 27]]⟩,
  ⟨[(2, 9)], 1, [18, 19], [[18, 19, 22]]⟩,
  ⟨[(0, 9)], 2, [15, 16], [[15, 17, 19], [16, 17, 38]]⟩,
  ⟨[(7, 9)], 2, [9, 13], [[9, 10, 14], [13, 14, 16]]⟩,
  ⟨[(0, 4), (2, 3), (3, 9), (4, 10), (5, 7), (6, 10), (7, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 76849737, 1097, 2400841, 139849, 2121, 33, 17179869188, 265],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [17], [], [], [20], [], [], [], [], [23], [], [0], [], [0, 1], [], [], [2], [], [], [2, 4], [], [5], [], [], [5, 6], [], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [17, 21], [], [5, 6, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 3], [8], [2, 4, 7], [0, 1, 2, 3, 4, 7, 8, 9, 10], [0, 1, 3, 8, 9], [17, 20, 21, 22, 23, 24, 25, 26, 27], [23, 27], [17, 21, 22], [20, 24], [17, 20, 21, 22, 24, 25]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0450


open D0450
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0450
namespace Bench.D0819
namespace D0819
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 12), (1, 20), (2, 3), (2, 12), (2, 19), (3, 4), (3, 14), (3, 19), (4, 5), (4, 14), (4, 15), (5, 6), (5, 15), (5, 16), (6, 7), (6, 16), (7, 8), (7, 16), (7, 17), (8, 9), (8, 17), (9, 10), (9, 13), (9, 17), (10, 11), (10, 13), (11, 13), (11, 20), (12, 13), (12, 19), (12, 20), (13, 17), (13, 19), (13, 20), (14, 15), (14, 18), (14, 19), (15, 16), (15, 18), (16, 17), (16, 18), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [39, 40, 47], [[39, 40, 47]]⟩,
  ⟨[(0, 2)], 1, [38, 42], [[38, 39, 42]]⟩,
  ⟨[], 1, [41, 44], [[41, 42, 44]]⟩,
  ⟨[(0, 3)], 2, [43, 46], [[45, 46, 47], [43, 44, 45]]⟩,
  ⟨[(1, 4)], 1, [10, 11], [[10, 11, 40]]⟩,
  ⟨[(2, 5)], 2, [9, 14], [[9, 10, 13], [13, 14, 38]]⟩,
  ⟨[(0, 4)], 2, [12, 17], [[16, 17, 41], [12, 14, 16]]⟩,
  ⟨[(1, 5)], 1, [35, 36], [[35, 36, 46]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 36]]⟩,
  ⟨[(2, 6)], 2, [6, 7], [[7, 8, 33], [6, 8, 11]]⟩,
  ⟨[(2, 7)], 1, [34, 37], [[32, 34, 37]]⟩,
  ⟨[(7, 8)], 1, [4, 5], [[4, 5, 34]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(7, 9)], 2, [30], [[30, 31, 37]]⟩,
  ⟨[(2, 9)], 2, [3], [[3, 4, 7]]⟩,
  ⟨[(5, 8)], 1, [26, 27], [[26, 27, 35]]⟩,
  ⟨[(2, 9)], 2, [25, 28], [[25, 26, 29], [28, 29, 30]]⟩,
  ⟨[(1, 9)], 1, [15, 19], [[15, 17, 19]]⟩,
  ⟨[(3, 9)], 2, [18, 22], [[21, 22, 43], [18, 19, 21]]⟩,
  ⟨[(2, 9)], 2, [20, 23], [[20, 22, 24], [23, 24, 27]]⟩,
  ⟨[(0, 7), (1, 5), (2, 6), (3, 7), (5, 7), (7, 9), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 76845641, 1097, 16969, 135753, 4493897, 549755814985, 265, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [11], [], [8], [], [], [], [15], [], [20], [], [], [19], [], [], [4], [], [3, 4], [], [], [0], [], [], [0, 1], [], [5], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 7, 8, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [8, 14], [11, 12], [0, 1, 7], [0, 1, 2, 3, 4, 7, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [20, 21], [], [15, 22], [18, 19], [20, 21, 26], [2, 3, 4], [18, 19, 20, 21, 25, 26], [2, 3, 4, 18, 19, 20, 21, 24, 25, 26], [2, 3, 4, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [15, 22, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0819


open D0819
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0819
namespace Bench.D0821
namespace D0821
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 17), (1, 2), (1, 12), (1, 17), (2, 3), (2, 12), (3, 4), (3, 12), (3, 16), (3, 19), (4, 5), (4, 16), (5, 6), (5, 13), (5, 16), (6, 7), (6, 13), (7, 8), (7, 13), (7, 18), (8, 9), (8, 18), (9, 10), (9, 15), (9, 18), (10, 11), (10, 14), (10, 15), (11, 14), (11, 17), (12, 17), (12, 19), (13, 16), (13, 18), (13, 19), (14, 15), (14, 17), (14, 20), (15, 18), (15, 20), (16, 19), (17, 19), (17, 20), (18, 19), (18, 20), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [28, 29, 37], [[28, 29, 37]]⟩,
  ⟨[], 1, [39, 41], [[37, 39, 41]]⟩,
  ⟨[(2, 3)], 1, [38, 44], [[38, 39, 44]]⟩,
  ⟨[(0, 4)], 2, [27, 31], [[27, 28, 30], [30, 31, 38]]⟩,
  ⟨[(2, 4)], 1, [40, 46], [[40, 41, 46]]⟩,
  ⟨[(0, 4)], 2, [43, 45], [[45, 46, 47], [43, 44, 47]]⟩,
  ⟨[(2, 5)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(4, 5)], 1, [32, 33], [[32, 33, 43]]⟩,
  ⟨[(4, 6)], 2, [0, 4], [[4, 5, 32], [0, 2, 5]]⟩,
  ⟨[(4, 6)], 1, [9, 11], [[9, 11, 33]]⟩,
  ⟨[(4, 7)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(0, 6), (1, 7)], 2, [24, 26], [[24, 25, 29], [25, 26, 40]]⟩,
  ⟨[(2, 7)], 1, [35, 36], [[35, 36, 45]]⟩,
  ⟨[(7, 8)], 1, [20, 21], [[20, 21, 35]]⟩,
  ⟨[(2, 8)], 2, [19, 22], [[19, 21, 23], [22, 23, 26]]⟩,
  ⟨[(4, 8), (7, 9)], 2, [10, 34], [[10, 11, 42], [34, 36, 42]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 34]]⟩,
  ⟨[(2, 10)], 2, [14, 17], [[14, 15, 18], [17, 18, 20]]⟩,
  ⟨[(2, 9), (8, 10)], 2, [8, 12], [[12, 13, 16], [8, 10, 13]]⟩,
  ⟨[(0, 5), (1, 5), (2, 5), (3, 9), (4, 10), (6, 8), (7, 10), (8, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 37193, 290083145, 38424905, 1097, 4, 2249033, 2121, 550045897033],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [17], [], [14], [], [13, 14], [], [], [], [1], [], [], [0, 1], [], [2], [], [2, 3], [], [], [7], [], [], [7, 8], [], [], [11], [23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27], [16, 17], [13, 14, 15], [0, 1, 4], [2, 3, 9], [0, 1, 4, 5, 6], [11, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 25, 26, 27], [], [7, 8, 12], [11, 26, 27], [5], [13, 14, 15, 16, 17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 26, 27], [0, 1, 2, 3, 4, 5, 6, 9, 10], [7, 8, 11, 12, 22, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 20, 22, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0821


open D0821
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0821
namespace Bench.D0822
namespace D0822
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 19), (1, 20), (2, 3), (2, 14), (2, 19), (3, 4), (3, 14), (3, 16), (4, 5), (4, 15), (4, 16), (5, 6), (5, 15), (6, 7), (6, 15), (6, 17), (7, 8), (7, 17), (7, 18), (8, 9), (8, 18), (9, 10), (9, 12), (9, 18), (10, 11), (10, 12), (11, 12), (11, 20), (12, 17), (12, 18), (12, 19), (12, 20), (13, 14), (13, 15), (13, 16), (13, 17), (13, 19), (14, 16), (14, 19), (15, 16), (15, 17), (17, 18), (17, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [6, 7, 10], [[6, 7, 10]]⟩,
  ⟨[], 1, [11, 41], [[10, 11, 41]]⟩,
  ⟨[(1, 3)], 1, [8, 42], [[7, 8, 42]]⟩,
  ⟨[(1, 3)], 2, [38, 40], [[36, 38, 41], [36, 40, 42]]⟩,
  ⟨[], 1, [39, 46], [[39, 40, 46]]⟩,
  ⟨[], 1, [32, 34], [[32, 34, 46]]⟩,
  ⟨[(1, 6)], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[(1, 6)], 2, [5, 35], [[4, 5, 47], [34, 35, 47]]⟩,
  ⟨[(6, 7)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [31], [[1, 2, 31]]⟩,
  ⟨[(6, 7)], 2, [30], [[30, 31, 35]]⟩,
  ⟨[(2, 7)], 1, [9, 14], [[9, 11, 14]]⟩,
  ⟨[(3, 7)], 2, [13, 37], [[13, 14, 43], [37, 38, 43]]⟩,
  ⟨[(4, 7)], 2, [44], [[37, 39, 44]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 44]]⟩,
  ⟨[(5, 8)], 1, [33, 45], [[32, 33, 45]]⟩,
  ⟨[(5, 8)], 2, [17, 22], [[21, 22, 45], [17, 19, 21]]⟩,
  ⟨[(4, 8), (7, 9)], 2, [12, 15], [[12, 13, 16], [15, 16, 18]]⟩,
  ⟨[(7, 9)], 1, [20, 24], [[20, 22, 24]]⟩,
  ⟨[(5, 9)], 2, [23, 26], [[23, 24, 27], [26, 27, 33]]⟩,
  ⟨[(2, 9)], 2, [25, 28], [[25, 26, 29], [28, 29, 30]]⟩,
  ⟨[(0, 6), (2, 6), (4, 8), (5, 7), (6, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[76714569, 68719476873, 137, 8777, 2121, 561737, 4362825, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [17], [], [], [20], [], [27], [], [], [], [14], [], [5], [], [5, 6], [], [], [8], [], [], [4], [], [], [2, 4], [], [0], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4, 7, 8, 9], [2, 3, 4], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [12, 13, 14, 23, 26, 27], [23, 26, 27], [5, 6, 10, 11, 12, 13, 14, 23, 26, 27], [20, 24, 25], [26, 27], [20, 25], [12, 14], [5, 6, 10], [7, 8], [5, 6, 10, 11, 12, 13, 14, 20, 22, 23, 24, 25, 26, 27], [17, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0822


open D0822
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D0822
namespace Bench.D1613
namespace D1613
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (1, 2), (1, 12), (1, 13), (1, 14), (2, 3), (2, 12), (2, 20), (3, 4), (3, 20), (4, 5), (4, 15), (4, 17), (4, 20), (5, 6), (5, 15), (6, 7), (6, 15), (6, 16), (7, 8), (7, 16), (8, 9), (8, 16), (8, 18), (9, 10), (9, 17), (9, 18), (9, 19), (10, 11), (10, 19), (11, 13), (11, 19), (12, 14), (12, 17), (12, 20), (13, 14), (13, 19), (14, 17), (14, 19), (15, 16), (15, 17), (15, 18), (16, 18), (17, 18), (17, 19), (17, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 6, 34], [[4, 6, 34]]⟩,
  ⟨[(0, 2)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[], 1, [9, 36], [[8, 9, 36]]⟩,
  ⟨[(0, 3)], 2, [39, 47], [[34, 35, 39], [35, 36, 47]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 47]]⟩,
  ⟨[(3, 5)], 1, [40, 46], [[39, 40, 46]]⟩,
  ⟨[(4, 6)], 1, [13, 42], [[13, 14, 42]]⟩,
  ⟨[(4, 7)], 1, [27, 29], [[27, 29, 46]]⟩,
  ⟨[(4, 8)], 2, [28, 43], [[27, 28, 45], [42, 43, 45]]⟩,
  ⟨[(1, 7), (5, 8)], 2, [5, 38], [[5, 6, 37], [37, 38, 40]]⟩,
  ⟨[(0, 7), (3, 8)], 2, [7, 10], [[10, 11, 15], [7, 9, 11]]⟩,
  ⟨[(3, 8)], 1, [32, 33], [[32, 33, 38]]⟩,
  ⟨[(4, 8)], 2, [26, 30], [[30, 31, 33], [26, 29, 31]]⟩,
  ⟨[(4, 9)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(0, 8)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(5, 8)], 1, [41, 44], [[41, 43, 44]]⟩,
  ⟨[(1, 8)], 2, [23, 24], [[24, 25, 44], [23, 25, 28]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 24]]⟩,
  ⟨[(1, 9)], 2, [18, 19], [[18, 20, 22], [19, 20, 41]]⟩,
  ⟨[(6, 9)], 2, [12, 16], [[12, 13, 17], [16, 17, 19]]⟩,
  ⟨[(0, 5), (1, 2), (2, 7), (4, 9), (5, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 4, 65, 9353, 1119369, 17545, 35984521, 547689609, 521],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [8], [], [], [26], [], [], [14], [], [], [], [13, 14], [], [0], [], [0, 1], [], [], [2], [], [2, 4], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 17, 18, 20], [6], [], [], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [10, 11], [27], [13, 14, 22, 24, 25, 26], [25, 26], [8, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [13, 14, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 3], [20], [0, 1, 2, 3, 4, 5, 7], [2, 4, 5], [0, 1, 2, 3, 4, 5, 7, 18, 20], [0, 1, 2, 3, 4, 5, 6, 7, 17, 18, 19, 20], [13, 14, 22]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1613


open D1613
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1613
namespace Bench.D1648
namespace D1648
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 16), (1, 19), (2, 3), (2, 16), (3, 4), (3, 16), (3, 17), (4, 5), (4, 17), (5, 6), (5, 14), (5, 17), (6, 7), (6, 12), (6, 14), (7, 8), (7, 12), (8, 9), (8, 12), (8, 13), (8, 18), (9, 10), (9, 18), (10, 11), (10, 15), (10, 18), (11, 15), (11, 19), (12, 13), (12, 14), (13, 14), (13, 15), (13, 16), (13, 18), (14, 16), (14, 17), (15, 16), (15, 18), (15, 19), (16, 17), (16, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [28, 29, 41], [[28, 29, 41]]⟩,
  ⟨[], 1, [35, 37], [[35, 37, 41]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 37]]⟩,
  ⟨[(1, 3)], 2, [21, 25], [[21, 24, 26], [25, 26, 29]]⟩,
  ⟨[(0, 4)], 1, [27, 30], [[27, 28, 30]]⟩,
  ⟨[], 1, [31, 42], [[30, 31, 42]]⟩,
  ⟨[(2, 5)], 2, [36, 44], [[40, 42, 44], [35, 36, 40]]⟩,
  ⟨[(1, 6)], 1, [22, 32], [[22, 23, 32]]⟩,
  ⟨[(5, 6)], 2, [33, 38], [[32, 33, 34], [34, 36, 38]]⟩,
  ⟨[(6, 7)], 1, [17, 18], [[17, 18, 33]]⟩,
  ⟨[(5, 8)], 2, [16, 19], [[19, 20, 22], [16, 17, 20]]⟩,
  ⟨[(5, 8)], 1, [13, 14], [[13, 14, 18]]⟩,
  ⟨[(6, 8)], 2, [15, 43], [[14, 15, 39], [38, 39, 43]]⟩,
  ⟨[(2, 9)], 1, [2], [[1, 2, 31]]⟩,
  ⟨[(1, 8)], 2, [0, 4], [[4, 5, 44], [0, 2, 5]]⟩,
  ⟨[(1, 9)], 1, [11, 12], [[11, 12, 15]]⟩,
  ⟨[(2, 9)], 2, [8, 9], [[8, 10, 12], [9, 10, 43]]⟩,
  ⟨[(1, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 9]]⟩,
  ⟨[(0, 8), (1, 9), (2, 10), (3, 9), (4, 10), (5, 6), (6, 7), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[141641, 8989001, 18761, 304687433, 17, 1097, 17377609, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [6], [], [0], [], [0, 1], [], [], [2], [], [], [2, 4], [], [], [10], [], [12], [], [11, 12], [], [], [], [21], [], [], [21, 22], [20], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [11, 12, 16], [10, 13], [10, 11, 12, 13, 14, 16], [21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16], [23], [0, 1, 2, 3, 4, 8, 9], [2, 4, 8], [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 22, 23, 24, 25], [21, 22, 25], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25], [0, 1, 3], [5, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1648


open D1648
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D1648
noncomputable def D0375seed1_0 := weave 18 Bench.D0375.init Bench.D0420.init
noncomputable def D0375seed1_1 := weave 18 Bench.D0450.init Bench.D0819.init
noncomputable def D0375seed1_2 := weave 18 Bench.D0821.init Bench.D0822.init
noncomputable def D0375seed1_3 := weave 18 Bench.D1613.init Bench.D1648.init
noncomputable def D0375seed2_0 := weave 19 D0375seed1_0 D0375seed1_1
noncomputable def D0375seed2_1 := weave 19 D0375seed1_2 D0375seed1_3
noncomputable def D0375seed3_0 := weave 20 D0375seed2_0 D0375seed2_1
theorem D0375v0 : Verified Wide12x3.dims Wide12x3.wires D0375seed3_0 0 D0375seed3_0 := start _ _ _
theorem D0375ck9 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 9 D0375seed3_0 = true := by decide +kernel
theorem D0375v9 : Verified Wide12x3.dims Wide12x3.wires D0375seed3_0 9 (validMask Wide12x3.dims) := chunk_verified (n:=9) Wide12x3.good Wide12x3.perm D0375v0 D0375ck9
theorem D0375split3_0 : Full Wide12x2.dims Wide12x2.wires D0375seed2_0 9 ∧ Full Wide12x2.dims Wide12x2.wires D0375seed2_1 9 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D0375v9
theorem D0375split2_0 : Full Wide12x1.dims Wide12x1.wires D0375seed1_0 9 ∧ Full Wide12x1.dims Wide12x1.wires D0375seed1_1 9 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0375split3_0.1
theorem D0375split2_1 : Full Wide12x1.dims Wide12x1.wires D0375seed1_2 9 ∧ Full Wide12x1.dims Wide12x1.wires D0375seed1_3 9 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D0375split3_0.2
theorem D0375split1_0 : Full gs net Bench.D0375.init 9 ∧ Full gs net Bench.D0420.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0375split2_0.1
theorem D0375split1_1 : Full gs net Bench.D0450.init 9 ∧ Full gs net Bench.D0819.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0375split2_0.2
theorem D0375split1_2 : Full gs net Bench.D0821.init 9 ∧ Full gs net Bench.D0822.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0375split2_1.1
theorem D0375split1_3 : Full gs net Bench.D1613.init 9 ∧ Full gs net Bench.D1648.init 9 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D0375split2_1.2
theorem Bench.D0375.result : Certified Bench.D0375.D0375.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0375.program_ok routing D0375split1_0.1
#print axioms Bench.D0375.result
theorem Bench.D0420.result : Certified Bench.D0420.D0420.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0420.program_ok routing D0375split1_0.2
#print axioms Bench.D0420.result
theorem Bench.D0450.result : Certified Bench.D0450.D0450.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0450.program_ok routing D0375split1_1.1
#print axioms Bench.D0450.result
theorem Bench.D0819.result : Certified Bench.D0819.D0819.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0819.program_ok routing D0375split1_1.2
#print axioms Bench.D0819.result
theorem Bench.D0821.result : Certified Bench.D0821.D0821.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0821.program_ok routing D0375split1_2.1
#print axioms Bench.D0821.result
theorem Bench.D0822.result : Certified Bench.D0822.D0822.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D0822.program_ok routing D0375split1_2.2
#print axioms Bench.D0822.result
theorem Bench.D1613.result : Certified Bench.D1613.D1613.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1613.program_ok routing D0375split1_3.1
#print axioms Bench.D1613.result
theorem Bench.D1648.result : Certified Bench.D1648.D1648.patch 9 :=
  DFlat.Cache.certify LocalDB.valid Bench.D1648.program_ok routing D0375split1_3.2
#print axioms Bench.D1648.result
