import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D2860
namespace D2860
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 16), (1, 20), (2, 3), (2, 12), (2, 16), (3, 4), (3, 12), (4, 5), (4, 12), (4, 13), (4, 14), (4, 15), (5, 6), (5, 15), (5, 19), (6, 7), (6, 19), (7, 8), (7, 18), (7, 19), (8, 9), (8, 14), (8, 17), (8, 18), (9, 10), (9, 17), (10, 11), (10, 17), (10, 21), (11, 20), (11, 21), (12, 13), (12, 16), (13, 14), (13, 16), (13, 17), (13, 20), (13, 21), (14, 15), (14, 17), (14, 18), (15, 18), (15, 19), (16, 20), (17, 21), (18, 19), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [21, 22, 27], [[21, 22, 27]]⟩,
  ⟨[], 1, [25, 44], [[25, 27, 44]]⟩,
  ⟨[], 1, [42, 45], [[42, 44, 45]]⟩,
  ⟨[(1, 3)], 2, [23, 46], [[45, 46, 49], [22, 23, 49]]⟩,
  ⟨[(2, 4)], 1, [26, 43], [[25, 26, 43]]⟩,
  ⟨[], 1, [37, 39], [[37, 39, 43]]⟩,
  ⟨[(1, 6)], 2, [13, 15], [[13, 14, 37], [14, 15, 42]]⟩,
  ⟨[(2, 5)], 2, [11, 18], [[11, 15, 17], [17, 18, 46]]⟩,
  ⟨[(1, 6)], 1, [41, 48], [[39, 41, 48]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 48]]⟩,
  ⟨[], 1, [30, 34], [[30, 32, 34]]⟩,
  ⟨[(6, 8)], 2, [33, 40], [[33, 34, 50], [40, 41, 50]]⟩,
  ⟨[(4, 8), (7, 9)], 2, [24, 28], [[24, 26, 29], [28, 29, 31]]⟩,
  ⟨[(1, 8), (3, 9)], 2, [16, 19], [[19, 20, 23], [16, 18, 20]]⟩,
  ⟨[(4, 9)], 1, [2], [[1, 2, 33]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(7, 9)], 2, [4, 38], [[38, 40, 47], [4, 5, 47]]⟩,
  ⟨[(2, 9)], 2, [12, 36], [[12, 13, 35], [35, 36, 38]]⟩,
  ⟨[(2, 9)], 2, [3, 7], [[7, 8, 36], [3, 4, 8]]⟩,
  ⟨[(2, 9)], 2, [6, 9], [[6, 7, 10], [9, 10, 12]]⟩,
  ⟨[(0, 7), (1, 2), (2, 9), (3, 10), (4, 5), (5, 8), (6, 8), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 8777, 16969, 33353, 17, 69798473, 4786761, 264777, 4, 4582869577],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [8], [], [], [3], [], [0], [], [0, 1], [], [], [], [], [19], [], [], [11], [], [], [10, 11], [], [10, 11, 19, 20, 22, 25, 26, 27, 28, 29], [], [29], [], [12], [], [12, 13], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [16], [0, 1, 4], [2, 3], [21], [0, 1, 2, 3, 4, 5], [10, 11, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8], [10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [22], [10, 11, 19, 20, 22, 24, 25, 26, 27, 28, 29], [10, 11, 19, 20, 22, 25, 26, 27], [10, 11, 19, 20, 25, 26], [19, 20], [7, 8], [12, 13, 17], [10, 11, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2860


open D2860
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2860
namespace Bench.D2866
namespace D2866
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 16), (1, 2), (1, 12), (1, 16), (2, 3), (2, 12), (3, 4), (3, 12), (3, 13), (4, 5), (4, 13), (4, 15), (5, 6), (5, 15), (6, 7), (6, 15), (6, 19), (7, 8), (7, 19), (8, 9), (8, 18), (8, 19), (9, 10), (9, 14), (9, 18), (10, 11), (10, 14), (10, 17), (11, 16), (11, 17), (12, 13), (12, 14), (12, 16), (12, 17), (13, 14), (13, 15), (13, 18), (14, 17), (14, 18), (15, 18), (15, 19), (16, 17), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 35, 39], [[33, 35, 39]]⟩,
  ⟨[], 1, [28, 29], [[28, 29, 39]]⟩,
  ⟨[(1, 3)], 1, [34, 43], [[34, 35, 43]]⟩,
  ⟨[(1, 3)], 2, [27, 30], [[30, 31, 43], [27, 29, 31]]⟩,
  ⟨[(2, 4)], 1, [24, 25], [[24, 25, 28]]⟩,
  ⟨[], 1, [26, 40], [[25, 26, 40]]⟩,
  ⟨[(0, 5)], 2, [32, 38], [[32, 33, 36], [36, 38, 40]]⟩,
  ⟨[(2, 6)], 1, [2], [[1, 2, 30]]⟩,
  ⟨[(1, 5)], 2, [0, 4], [[4, 5, 34], [0, 2, 5]]⟩,
  ⟨[(2, 6)], 1, [37, 41], [[37, 38, 41]]⟩,
  ⟨[(6, 7)], 1, [12, 13], [[12, 13, 37]]⟩,
  ⟨[(1, 8)], 2, [8, 9], [[8, 10, 12], [9, 10, 32]]⟩,
  ⟨[(2, 7)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(6, 8)], 1, [42, 44], [[41, 42, 44]]⟩,
  ⟨[(0, 8)], 2, [21, 23], [[22, 23, 44], [21, 22, 26]]⟩,
  ⟨[(0, 9)], 1, [17, 18], [[17, 18, 42]]⟩,
  ⟨[(1, 10)], 2, [11, 14], [[14, 15, 17], [11, 13, 15]]⟩,
  ⟨[(0, 9), (1, 10)], 2, [16, 19], [[16, 18, 20], [19, 20, 23]]⟩,
  ⟨[(0, 5), (1, 7), (2, 6), (3, 6), (4, 5), (5, 7), (6, 9), (7, 10), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 1097, 36260169, 8521, 4, 556353865, 4802889, 280905],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [15], [], [9], [], [8, 9], [], [], [10], [], [], [3], [], [2, 3], [], [], [0], [], [], [0, 1], [], [], [6], [], [20], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25], [22], [8, 9, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19], [14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 18, 19], [10, 12], [0, 1, 2, 3, 4, 5, 7, 10, 12, 13], [20, 24], [6, 19], [0, 1, 2, 3, 4, 5, 7], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 23, 24, 25], [0, 1, 5]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2866


open D2866
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2866
namespace Bench.D2871
namespace D2871
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (0, 18), (1, 2), (1, 12), (1, 13), (1, 15), (2, 3), (2, 15), (3, 4), (3, 15), (3, 16), (4, 5), (4, 16), (5, 6), (5, 16), (5, 20), (6, 7), (6, 12), (6, 14), (6, 20), (7, 8), (7, 14), (8, 9), (8, 14), (8, 19), (9, 10), (9, 19), (10, 11), (10, 18), (10, 19), (11, 18), (12, 13), (12, 14), (12, 15), (12, 17), (12, 20), (13, 17), (13, 18), (14, 17), (14, 19), (15, 16), (15, 20), (16, 20), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [45, 46, 47], [[45, 46, 47]]⟩,
  ⟨[(1, 2)], 1, [40, 41], [[40, 41, 46]]⟩,
  ⟨[(2, 3)], 1, [34, 36], [[34, 36, 40]]⟩,
  ⟨[(0, 3)], 2, [33, 39], [[33, 36, 38], [38, 39, 45]]⟩,
  ⟨[(1, 4)], 1, [30, 31], [[30, 31, 47]]⟩,
  ⟨[(4, 5)], 1, [29, 32], [[29, 30, 32]]⟩,
  ⟨[], 1, [3], [[1, 3, 32]]⟩,
  ⟨[(1, 5)], 2, [2], [[2, 3, 39]]⟩,
  ⟨[(0, 5)], 1, [19, 20], [[19, 20, 34]]⟩,
  ⟨[(5, 6)], 1, [21, 37], [[19, 21, 37]]⟩,
  ⟨[], 1, [35, 43], [[35, 37, 43]]⟩,
  ⟨[(3, 8)], 2, [6, 7], [[5, 6, 33], [5, 7, 35]]⟩,
  ⟨[(0, 8)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(5, 7)], 1, [18, 23], [[18, 20, 23]]⟩,
  ⟨[(2, 7)], 2, [22, 26], [[22, 23, 25], [25, 26, 41]]⟩,
  ⟨[(6, 8)], 1, [15, 17], [[15, 17, 21]]⟩,
  ⟨[(3, 8)], 2, [16, 42], [[16, 17, 44], [42, 43, 44]]⟩,
  ⟨[(4, 8), (6, 9)], 2, [24, 27], [[24, 26, 28], [27, 28, 31]]⟩,
  ⟨[(0, 9)], 1, [4, 9], [[4, 7, 9]]⟩,
  ⟨[(6, 9)], 2, [8, 12], [[11, 12, 42], [8, 9, 11]]⟩,
  ⟨[(4, 9)], 2, [10, 13], [[10, 12, 14], [13, 14, 16]]⟩,
  ⟨[(0, 5), (1, 6), (2, 4), (3, 9), (4, 10), (5, 9), (6, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[33, 4, 1090833, 129, 4369, 68719476769, 8, 71607569, 140561],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [13], [], [], [4], [], [3, 4], [], [], [0], [], [0, 1], [], [], [0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17], [], [9], [], [12], [], [10, 12], [], [], [5], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27], [13, 14], [0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 18], [15], [], [0, 1, 2, 3, 4, 7, 8, 15, 16], [13, 14, 23], [19], [0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 18, 25], [10, 11, 12], [2, 3, 4], [0, 1, 2, 3, 4, 7, 8], [0, 1, 7], [13, 14, 19, 23, 24], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 25, 26], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2871


open D2871
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2871
namespace Bench.D2872
namespace D2872
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 13), (0, 18), (1, 2), (1, 12), (1, 13), (1, 20), (2, 3), (2, 16), (2, 20), (3, 4), (3, 16), (4, 5), (4, 15), (4, 16), (5, 6), (5, 15), (6, 7), (6, 12), (6, 14), (6, 15), (7, 8), (7, 14), (8, 9), (8, 14), (8, 19), (9, 10), (9, 19), (10, 11), (10, 18), (10, 19), (11, 18), (12, 13), (12, 14), (12, 15), (12, 17), (12, 20), (13, 17), (13, 18), (14, 17), (14, 19), (15, 16), (15, 20), (16, 20), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [3, 32], [[1, 3, 32]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 32]]⟩,
  ⟨[], 1, [31, 47], [[30, 31, 47]]⟩,
  ⟨[], 1, [45, 46], [[45, 46, 47]]⟩,
  ⟨[(0, 4)], 2, [2, 38], [[2, 3, 39], [38, 39, 45]]⟩,
  ⟨[], 1, [33, 36], [[33, 36, 38]]⟩,
  ⟨[(0, 4)], 2, [34, 41], [[34, 36, 40], [40, 41, 46]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 41]]⟩,
  ⟨[(2, 5)], 2, [24, 27], [[24, 26, 28], [27, 28, 31]]⟩,
  ⟨[(4, 6)], 1, [19, 20], [[19, 20, 34]]⟩,
  ⟨[(2, 6)], 2, [18, 22], [[22, 23, 25], [18, 20, 23]]⟩,
  ⟨[(2, 7)], 1, [21, 35], [[19, 21, 35]]⟩,
  ⟨[], 1, [37, 43], [[35, 37, 43]]⟩,
  ⟨[(0, 9)], 2, [6, 7], [[5, 7, 37], [5, 6, 33]]⟩,
  ⟨[(3, 9)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(0, 8)], 1, [42, 44], [[42, 43, 44]]⟩,
  ⟨[(3, 8)], 2, [4, 9], [[4, 7, 10], [9, 10, 44]]⟩,
  ⟨[(3, 9)], 1, [14, 15], [[14, 15, 42]]⟩,
  ⟨[(7, 10)], 2, [13, 16], [[13, 14, 17], [16, 17, 21]]⟩,
  ⟨[(3, 9), (7, 10)], 2, [8, 11], [[11, 12, 15], [8, 9, 12]]⟩,
  ⟨[(1, 8), (2, 9), (3, 10), (4, 10), (5, 7), (7, 9), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[33, 4, 1124625, 18705, 529, 68719476769, 8, 71641361, 129],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [8], [], [], [], [5], [], [1], [], [], [0, 1], [], [2], [], [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12], [], [2, 3], [], [14], [], [13, 14], [], [], [16], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [8, 10], [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 15], [0, 1, 4, 5, 6, 7, 9, 11], [], [9], [8, 10, 21], [22], [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 15, 19], [13, 14, 18], [0, 1, 4], [0, 1, 4, 5, 6, 7], [5, 6], [8, 10, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2872


open D2872
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2872
namespace Bench.D2878
namespace D2878
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 15), (0, 16), (1, 2), (1, 15), (2, 3), (2, 12), (2, 14), (2, 15), (3, 4), (3, 14), (4, 5), (4, 14), (4, 20), (5, 6), (5, 20), (6, 7), (6, 18), (6, 20), (7, 8), (7, 12), (7, 13), (7, 18), (8, 9), (8, 13), (9, 10), (9, 13), (9, 19), (10, 11), (10, 19), (11, 16), (11, 19), (12, 13), (12, 14), (12, 15), (12, 17), (12, 18), (13, 17), (13, 19), (14, 18), (14, 20), (15, 16), (15, 17), (16, 17), (16, 19), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [42, 43, 44], [[42, 43, 44]]⟩,
  ⟨[(1, 2)], 1, [35, 36], [[35, 36, 43]]⟩,
  ⟨[], 1, [33, 38], [[33, 36, 38]]⟩,
  ⟨[(1, 3)], 2, [39, 45], [[38, 39, 46], [44, 45, 46]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 45]]⟩,
  ⟨[(4, 5)], 1, [3], [[1, 3, 31]]⟩,
  ⟨[(0, 4)], 2, [2], [[2, 3, 42]]⟩,
  ⟨[(0, 4)], 1, [29, 30], [[29, 30, 32]]⟩,
  ⟨[(3, 4)], 2, [26, 27], [[27, 28, 39], [26, 28, 30]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 27]]⟩,
  ⟨[(1, 5)], 2, [20, 21], [[20, 22, 25], [21, 22, 33]]⟩,
  ⟨[(2, 6)], 1, [7, 9], [[7, 9, 35]]⟩,
  ⟨[(6, 7)], 1, [8, 34], [[7, 8, 34]]⟩,
  ⟨[(2, 7)], 2, [23, 40], [[21, 23, 37], [34, 37, 40]]⟩,
  ⟨[], 1, [41, 47], [[40, 41, 47]]⟩,
  ⟨[(7, 8)], 2, [17, 19], [[18, 19, 47], [17, 18, 23]]⟩,
  ⟨[(0, 8), (6, 9)], 2, [0, 4], [[0, 2, 5], [4, 5, 9]]⟩,
  ⟨[(7, 9)], 1, [13, 14], [[13, 14, 41]]⟩,
  ⟨[(2, 10)], 2, [6, 10], [[10, 11, 13], [6, 8, 11]]⟩,
  ⟨[(2, 9), (6, 10)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(0, 8), (1, 7), (3, 6), (4, 9), (5, 10), (6, 8), (7, 10), (8, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 4363345, 273, 4, 8, 68719476881, 300113, 286430289, 17489],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [5], [], [], [], [5, 6], [], [3], [], [2, 3], [], [], [0], [], [], [0, 1], [], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12], [], [8], [], [14], [], [14, 16], [], [], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27], [18, 19], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 15], [12], [5, 6, 13], [], [0, 1, 2, 3, 4, 7, 9, 11, 12], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 15, 25], [14, 16, 17], [0, 1, 2, 3, 4, 7, 9], [2, 3, 4], [20], [5, 6, 13, 26], [5, 6, 13, 20, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 23, 25], [0, 1, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2878


open D2878
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D2878
namespace Bench.D3104
namespace D3104
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 17), (1, 20), (2, 3), (2, 12), (2, 16), (2, 17), (3, 4), (3, 16), (3, 18), (4, 5), (4, 18), (5, 6), (5, 15), (5, 18), (6, 7), (6, 12), (6, 14), (6, 15), (7, 8), (7, 14), (8, 9), (8, 13), (8, 14), (8, 19), (9, 10), (9, 19), (10, 11), (10, 19), (10, 21), (11, 20), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (13, 14), (13, 17), (13, 19), (15, 16), (15, 18), (16, 18), (17, 19), (17, 20), (17, 21), (19, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 33], [[1, 2, 33]]⟩,
  ⟨[], 1, [34, 50], [[33, 34, 50]]⟩,
  ⟨[], 1, [47, 48], [[47, 48, 50]]⟩,
  ⟨[(0, 3)], 2, [0, 4], [[4, 5, 47], [0, 2, 5]]⟩,
  ⟨[(1, 3)], 1, [30, 32], [[30, 32, 34]]⟩,
  ⟨[(0, 3)], 2, [31, 46], [[31, 32, 49], [46, 48, 49]]⟩,
  ⟨[], 1, [41, 42], [[41, 42, 46]]⟩,
  ⟨[], 1, [25, 27], [[25, 27, 42]]⟩,
  ⟨[(5, 6)], 1, [26, 40], [[25, 26, 40]]⟩,
  ⟨[(4, 6)], 2, [36, 39], [[35, 39, 41], [35, 36, 40]]⟩,
  ⟨[], 1, [7, 9], [[7, 9, 39]]⟩,
  ⟨[(7, 8)], 1, [8, 38], [[7, 8, 38]]⟩,
  ⟨[], 1, [37, 43], [[37, 38, 43]]⟩,
  ⟨[(6, 10)], 2, [20, 21], [[19, 21, 37], [19, 20, 36]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [3], [[3, 4, 9]]⟩,
  ⟨[(6, 9)], 1, [44, 45], [[43, 44, 45]]⟩,
  ⟨[(7, 10)], 2, [15, 17], [[15, 16, 21], [16, 17, 44]]⟩,
  ⟨[(7, 9), (8, 10)], 2, [6, 12], [[6, 8, 11], [11, 12, 45]]⟩,
  ⟨[(8, 9)], 2, [10, 13], [[13, 14, 17], [10, 12, 14]]⟩,
  ⟨[(3, 9), (5, 10)], 2, [24, 28], [[24, 27, 29], [28, 29, 31]]⟩,
  ⟨[(1, 9), (4, 10)], 2, [18, 22], [[18, 20, 23], [22, 23, 26]]⟩,
  ⟨[(0, 2), (1, 6), (2, 8), (4, 5), (5, 7), (6, 9), (7, 10), (8, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 38052937, 1090633, 74825, 265, 17, 4169, 138716233, 4, 4584678473],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [26], [], [], [], [11], [], [6], [], [], [5], [], [], [4, 5], [], [4, 5, 6, 7, 8, 9, 10, 12, 14, 15], [], [8], [], [0], [], [], [0, 1], [], [], [2], [], [2, 3], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [24], [0, 1, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 18, 19], [4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15], [4, 5, 6, 7, 9, 10, 14, 15], [15], [11, 16], [0, 1, 19], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [20], [4, 5, 6, 7, 9, 10], [4, 5, 9], [6, 7], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [2, 3, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3104


open D3104
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3104
namespace Bench.D3113
namespace D3113
noncomputable def patch : Patch := ⟨12, 8, [(0, 1), (0, 11), (0, 13), (0, 18), (1, 2), (1, 18), (2, 3), (2, 15), (2, 18), (3, 4), (3, 15), (3, 19), (4, 5), (4, 19), (5, 6), (5, 12), (5, 19), (6, 7), (6, 12), (6, 16), (7, 8), (7, 16), (8, 9), (8, 14), (8, 16), (9, 10), (9, 14), (9, 17), (10, 11), (10, 17), (11, 13), (11, 17), (12, 13), (12, 14), (12, 15), (12, 16), (12, 19), (13, 14), (13, 15), (13, 17), (13, 18), (14, 16), (14, 17), (15, 18), (15, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [7, 8, 43], [[7, 8, 43]]⟩,
  ⟨[], 1, [38, 40], [[38, 40, 43]]⟩,
  ⟨[], 1, [2, 3], [[2, 3, 40]]⟩,
  ⟨[(1, 3)], 2, [0, 4], [[0, 3, 5], [4, 5, 8]]⟩,
  ⟨[(1, 4)], 1, [30], [[1, 2, 30]]⟩,
  ⟨[(2, 4)], 1, [32, 34], [[32, 34, 38]]⟩,
  ⟨[(4, 5)], 1, [33, 37], [[32, 33, 37]]⟩,
  ⟨[(2, 5)], 2, [31, 42], [[37, 39, 42], [30, 31, 39]]⟩,
  ⟨[], 1, [26, 27], [[26, 27, 42]]⟩,
  ⟨[(5, 6)], 2, [25, 28], [[25, 27, 29], [28, 29, 31]]⟩,
  ⟨[(5, 7)], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[(2, 7)], 2, [24, 35], [[23, 24, 41], [33, 35, 41]]⟩,
  ⟨[(7, 8)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[(7, 8)], 2, [17, 18], [[18, 19, 35], [17, 19, 21]]⟩,
  ⟨[], 1, [14, 15], [[14, 15, 18]]⟩,
  ⟨[(4, 9)], 2, [16, 44], [[34, 36, 44], [15, 16, 36]]⟩,
  ⟨[(0, 9)], 2, [6, 11], [[10, 11, 44], [6, 7, 10]]⟩,
  ⟨[(0, 9)], 2, [9, 12], [[9, 11, 13], [12, 13, 16]]⟩,
  ⟨[(0, 3), (2, 3), (3, 9), (4, 10), (5, 10), (6, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37457, 4, 9589329, 145, 545361, 139612753, 8, 2129],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [], [], [], [21], [], [], [21, 22], [], [3], [], [], [0], [], [], [0, 1], [], [6], [], [], [8], [], [], [8, 9], [], [12], [], [], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25], [13, 14], [0, 1, 2, 3, 4, 5, 19, 21, 22, 23, 24, 25], [6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5], [6, 7], [0, 1, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19, 21, 22, 23, 24, 25], [21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 19, 21, 22, 23, 24, 25], [23], [8, 9, 10], [12, 15], [21, 22, 25], [2, 3]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3113


open D3113
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3113
namespace Bench.D3114
namespace D3114
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 15), (0, 16), (0, 20), (1, 2), (1, 12), (1, 15), (2, 3), (2, 12), (3, 4), (3, 12), (3, 17), (4, 5), (4, 17), (4, 18), (5, 6), (5, 18), (6, 7), (6, 14), (6, 18), (7, 8), (7, 13), (7, 14), (8, 9), (8, 13), (8, 19), (9, 10), (9, 19), (10, 11), (10, 19), (10, 20), (11, 20), (12, 13), (12, 14), (12, 15), (12, 17), (13, 14), (13, 15), (13, 16), (13, 19), (14, 17), (14, 18), (15, 16), (16, 19), (16, 20), (17, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [4, 32], [[1, 4, 32]]⟩,
  ⟨[], 1, [29, 31], [[29, 31, 32]]⟩,
  ⟨[], 1, [30, 47], [[30, 31, 47]]⟩,
  ⟨[(0, 2)], 2, [3, 44], [[44, 45, 47], [3, 4, 45]]⟩,
  ⟨[], 1, [39, 40], [[39, 40, 44]]⟩,
  ⟨[(2, 4)], 2, [2, 38], [[2, 3, 43], [38, 39, 43]]⟩,
  ⟨[(2, 4)], 1, [25, 26], [[25, 26, 40]]⟩,
  ⟨[(0, 4)], 2, [24, 27], [[24, 26, 28], [27, 28, 30]]⟩,
  ⟨[(2, 5)], 1, [33, 35], [[33, 35, 38]]⟩,
  ⟨[(3, 5)], 2, [0, 6], [[6, 7, 35], [0, 2, 7]]⟩,
  ⟨[], 1, [5, 9], [[5, 6, 9]]⟩,
  ⟨[], 1, [8, 11], [[8, 9, 11]]⟩,
  ⟨[], 1, [12, 36], [[11, 12, 36]]⟩,
  ⟨[(3, 8)], 2, [37, 41], [[34, 36, 41], [33, 34, 37]]⟩,
  ⟨[(0, 9)], 2, [21, 23], [[22, 23, 37], [21, 22, 25]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 23]]⟩,
  ⟨[(0, 9)], 2, [20, 46], [[41, 42, 46], [19, 20, 42]]⟩,
  ⟨[(3, 9)], 2, [10, 15], [[10, 12, 14], [14, 15, 46]]⟩,
  ⟨[(3, 9)], 2, [13, 16], [[13, 15, 17], [16, 17, 20]]⟩,
  ⟨[(0, 5), (1, 6), (2, 7), (4, 9), (5, 10), (6, 10), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[65, 4531489, 599329, 4, 8, 4385, 34081, 69543201, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [], [15], [], [13], [], [12, 13], [], [], [2], [], [], [0], [], [], [0, 1], [], [], [6], [], [8], [], [], [17], [], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 9, 11, 12, 13], [14, 15], [11, 12, 13], [6, 7], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21], [8, 19], [0, 1, 2, 3, 4, 5], [0, 1, 5], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22], [24], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3114


open D3114
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D3114
noncomputable def D2860seed1_0 := weave 18 Bench.D2860.init Bench.D2866.init
noncomputable def D2860seed1_1 := weave 18 Bench.D2871.init Bench.D2872.init
noncomputable def D2860seed1_2 := weave 18 Bench.D2878.init Bench.D3104.init
noncomputable def D2860seed1_3 := weave 18 Bench.D3113.init Bench.D3114.init
noncomputable def D2860seed2_0 := weave 19 D2860seed1_0 D2860seed1_1
noncomputable def D2860seed2_1 := weave 19 D2860seed1_2 D2860seed1_3
noncomputable def D2860seed3_0 := weave 20 D2860seed2_0 D2860seed2_1
theorem D2860v0 : Verified Wide12x3.dims Wide12x3.wires D2860seed3_0 0 D2860seed3_0 := start _ _ _
theorem D2860ck10 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 10 D2860seed3_0 = true := by decide +kernel
theorem D2860v10 : Verified Wide12x3.dims Wide12x3.wires D2860seed3_0 10 (validMask Wide12x3.dims) := chunk_verified (n:=10) Wide12x3.good Wide12x3.perm D2860v0 D2860ck10
theorem D2860split3_0 : Full Wide12x2.dims Wide12x2.wires D2860seed2_0 10 ∧ Full Wide12x2.dims Wide12x2.wires D2860seed2_1 10 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D2860v10
theorem D2860split2_0 : Full Wide12x1.dims Wide12x1.wires D2860seed1_0 10 ∧ Full Wide12x1.dims Wide12x1.wires D2860seed1_1 10 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2860split3_0.1
theorem D2860split2_1 : Full Wide12x1.dims Wide12x1.wires D2860seed1_2 10 ∧ Full Wide12x1.dims Wide12x1.wires D2860seed1_3 10 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D2860split3_0.2
theorem D2860split1_0 : Full gs net Bench.D2860.init 10 ∧ Full gs net Bench.D2866.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2860split2_0.1
theorem D2860split1_1 : Full gs net Bench.D2871.init 10 ∧ Full gs net Bench.D2872.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2860split2_0.2
theorem D2860split1_2 : Full gs net Bench.D2878.init 10 ∧ Full gs net Bench.D3104.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2860split2_1.1
theorem D2860split1_3 : Full gs net Bench.D3113.init 10 ∧ Full gs net Bench.D3114.init 10 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D2860split2_1.2
theorem Bench.D2860.result : Certified Bench.D2860.D2860.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2860.program_ok routing D2860split1_0.1
#print axioms Bench.D2860.result
theorem Bench.D2866.result : Certified Bench.D2866.D2866.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2866.program_ok routing D2860split1_0.2
#print axioms Bench.D2866.result
theorem Bench.D2871.result : Certified Bench.D2871.D2871.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2871.program_ok routing D2860split1_1.1
#print axioms Bench.D2871.result
theorem Bench.D2872.result : Certified Bench.D2872.D2872.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2872.program_ok routing D2860split1_1.2
#print axioms Bench.D2872.result
theorem Bench.D2878.result : Certified Bench.D2878.D2878.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D2878.program_ok routing D2860split1_2.1
#print axioms Bench.D2878.result
theorem Bench.D3104.result : Certified Bench.D3104.D3104.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3104.program_ok routing D2860split1_2.2
#print axioms Bench.D3104.result
theorem Bench.D3113.result : Certified Bench.D3113.D3113.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3113.program_ok routing D2860split1_3.1
#print axioms Bench.D3113.result
theorem Bench.D3114.result : Certified Bench.D3114.D3114.patch 10 :=
  DFlat.Cache.certify LocalDB.valid Bench.D3114.program_ok routing D2860split1_3.2
#print axioms Bench.D3114.result
