import Wide12x3
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires12 Routes12
namespace Bench.D5108
namespace D5108
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 15), (1, 2), (1, 15), (1, 16), (2, 3), (2, 16), (3, 4), (3, 12), (3, 16), (4, 5), (4, 12), (4, 17), (5, 6), (5, 17), (5, 20), (6, 7), (6, 20), (7, 8), (7, 19), (7, 20), (8, 9), (8, 18), (8, 19), (9, 10), (9, 13), (9, 18), (10, 11), (10, 13), (10, 14), (11, 14), (11, 15), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 18), (14, 15), (15, 16), (17, 18), (17, 19), (17, 20), (18, 19), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [29, 30, 39], [[29, 30, 39]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 39]]⟩,
  ⟨[(0, 3)], 1, [25, 26], [[25, 26, 29]]⟩,
  ⟨[(2, 3)], 2, [27, 38], [[33, 38, 40], [26, 27, 40]]⟩,
  ⟨[(1, 4)], 1, [28, 31], [[28, 30, 31]]⟩,
  ⟨[(0, 4)], 2, [32, 35], [[34, 35, 41], [31, 32, 41]]⟩,
  ⟨[(4, 5)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(4, 5)], 2, [5, 36], [[4, 5, 42], [35, 36, 42]]⟩,
  ⟨[(1, 6)], 1, [37, 43], [[37, 38, 43]]⟩,
  ⟨[(3, 7)], 1, [22, 23], [[22, 23, 27]]⟩,
  ⟨[(3, 7)], 2, [24, 44], [[23, 24, 46], [43, 44, 46]]⟩,
  ⟨[(1, 8)], 1, [9, 10], [[9, 10, 36]]⟩,
  ⟨[(6, 9)], 2, [8, 13], [[8, 9, 12], [12, 13, 37]]⟩,
  ⟨[(1, 9)], 1, [45, 47], [[44, 45, 47]]⟩,
  ⟨[(1, 10)], 2, [11, 16], [[11, 13, 15], [15, 16, 45]]⟩,
  ⟨[(1, 9), (7, 10)], 2, [19, 21], [[19, 20, 24], [20, 21, 47]]⟩,
  ⟨[(7, 9)], 2, [14, 17], [[14, 16, 18], [17, 18, 21]]⟩,
  ⟨[(5, 9), (6, 10)], 2, [3, 6], [[3, 5, 7], [6, 7, 10]]⟩,
  ⟨[(0, 4), (1, 9), (2, 10), (3, 8), (4, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 71977289, 1112164681, 4, 33, 8521, 9062729, 1198409, 67913],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [18], [], [], [0], [], [], [0, 1], [], [9], [], [], [6], [], [], [2], [], [], [2, 3], [], [], [4], [], [], [14], [], [25], [], [22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27], [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 23, 24], [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 23, 24, 25, 26, 27], [0, 1, 11, 16, 17, 18], [0, 1, 11], [9, 10], [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15], [25, 27], [14, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 23, 24, 25, 26, 27], [16, 18], [2, 3, 4, 5, 6, 7, 8, 12, 13], [2, 3, 5, 6, 7, 8], [6, 7], [4, 12], [2, 3, 5]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5108


open D5108
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5108
namespace Bench.D5109
namespace D5109
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 16), (0, 18), (1, 2), (1, 12), (1, 16), (2, 3), (2, 12), (2, 19), (3, 4), (3, 19), (3, 20), (4, 5), (4, 20), (5, 6), (5, 14), (5, 20), (6, 7), (6, 14), (6, 17), (7, 8), (7, 17), (8, 9), (8, 13), (8, 17), (9, 10), (9, 13), (9, 15), (10, 11), (10, 15), (10, 18), (11, 18), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 19), (13, 15), (13, 17), (14, 17), (14, 19), (14, 20), (15, 16), (15, 18), (16, 18), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 3, 46], [[2, 3, 46]]⟩,
  ⟨[(0, 2)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[], 1, [5, 36], [[5, 6, 36]]⟩,
  ⟨[(0, 3)], 2, [35, 45], [[35, 36, 44], [44, 45, 46]]⟩,
  ⟨[(1, 4)], 1, [32], [[1, 3, 32]]⟩,
  ⟨[(1, 3)], 2, [29, 30], [[30, 31, 45], [29, 31, 32]]⟩,
  ⟨[], 0, [42, 43, 47], [[42, 43, 47]]⟩,
  ⟨[], 1, [11, 12], [[11, 12, 47]]⟩,
  ⟨[(5, 8)], 1, [34, 38], [[34, 38, 42]]⟩,
  ⟨[(7, 8)], 2, [7, 8], [[8, 9, 38], [7, 9, 11]]⟩,
  ⟨[(0, 8)], 2, [4], [[4, 5, 8]]⟩,
  ⟨[(4, 8)], 1, [26, 28], [[26, 28, 30]]⟩,
  ⟨[(1, 8)], 2, [27, 33], [[27, 28, 39], [33, 35, 39]]⟩,
  ⟨[(7, 8)], 2, [40, 41], [[33, 37, 40], [34, 37, 41]]⟩,
  ⟨[(7, 9)], 2, [23, 25], [[24, 25, 40], [23, 24, 27]]⟩,
  ⟨[(6, 9)], 1, [16, 17], [[16, 17, 43]]⟩,
  ⟨[(7, 10)], 2, [15, 20], [[19, 20, 41], [15, 16, 19]]⟩,
  ⟨[(6, 9)], 2, [18, 21], [[18, 20, 22], [21, 22, 25]]⟩,
  ⟨[(5, 9), (7, 10)], 2, [10, 13], [[10, 12, 14], [13, 14, 17]]⟩,
  ⟨[(0, 2), (1, 4), (3, 9), (4, 10), (5, 6), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[33, 19178641, 74897, 279225489, 4, 1090705, 8, 529, 4241],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [26], [], [14], [], [], [16], [], [], [0], [], [], [0, 1], [], [5], [], [], [2], [], [], [2, 3], [], [8], [], [], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 14, 15, 16, 17, 18, 19], [0, 1, 6, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19], [25, 26], [0, 1, 4, 5, 6, 10, 14, 15, 16, 17, 18, 19], [14, 15], [8, 11], [2, 3, 7], [4, 5], [0, 1, 6, 16, 18, 19], [0, 1, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 23, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 23, 24, 25, 26, 27], [27], [16, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5109


open D5109
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5109
namespace Bench.D5110
namespace D5110
noncomputable def patch : Patch := ⟨12, 9, [(0, 1), (0, 11), (0, 14), (0, 20), (1, 2), (1, 13), (1, 14), (2, 3), (2, 13), (2, 16), (3, 4), (3, 16), (4, 5), (4, 16), (4, 17), (4, 19), (5, 6), (5, 19), (6, 7), (6, 18), (6, 19), (7, 8), (7, 18), (8, 9), (8, 12), (8, 18), (9, 10), (9, 12), (9, 15), (10, 11), (10, 15), (10, 20), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 16), (14, 15), (14, 20), (15, 20), (16, 17), (17, 18), (17, 19), (18, 19)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [33, 34, 39], [[33, 34, 39]]⟩,
  ⟨[(0, 2)], 1, [36, 40], [[33, 36, 40]]⟩,
  ⟨[], 1, [8, 9], [[8, 9, 40]]⟩,
  ⟨[(0, 4)], 2, [4, 6], [[5, 6, 39], [4, 5, 8]]⟩,
  ⟨[(1, 4)], 1, [35, 41], [[34, 35, 41]]⟩,
  ⟨[], 1, [42, 43], [[41, 42, 43]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 43]]⟩,
  ⟨[], 1, [29, 32], [[29, 31, 32]]⟩,
  ⟨[], 1, [3], [[1, 3, 32]]⟩,
  ⟨[(5, 7)], 2, [2], [[2, 3, 42]]⟩,
  ⟨[(1, 6)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(1, 5), (4, 6)], 2, [26, 27], [[26, 28, 30], [27, 28, 35]]⟩,
  ⟨[(0, 6)], 1, [7, 11], [[7, 9, 11]]⟩,
  ⟨[(2, 7)], 1, [37, 44], [[36, 37, 44]]⟩,
  ⟨[(2, 7)], 2, [10, 14], [[10, 11, 13], [13, 14, 44]]⟩,
  ⟨[(2, 8)], 1, [38, 45], [[37, 38, 45]]⟩,
  ⟨[(2, 8)], 2, [15, 47], [[45, 46, 47], [14, 15, 46]]⟩,
  ⟨[(0, 8), (2, 9)], 2, [23, 25], [[23, 24, 27], [24, 25, 38]]⟩,
  ⟨[(2, 9)], 1, [19, 20], [[19, 20, 47]]⟩,
  ⟨[(0, 9)], 2, [12, 16], [[12, 15, 17], [16, 17, 20]]⟩,
  ⟨[(0, 9), (2, 10)], 2, [18, 21], [[18, 19, 22], [21, 22, 25]]⟩,
  ⟨[(0, 4), (1, 3), (2, 6), (3, 7), (5, 6), (6, 9), (7, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[19207313, 33, 4, 279254161, 529, 17553, 595089, 33937, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [], [], [], [], [16], [], [24], [], [], [13], [], [10, 13], [], [], [], [2], [], [], [2, 3], [], [0], [], [], [0, 1], [], [5], [], [], [14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 24, 25, 26], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 16, 23, 24, 25, 26, 27], [5, 15], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 6, 7, 8, 9], [0, 1, 6], [16, 23], [24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 22, 23, 24, 25, 26, 27], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27], [10, 11, 13], [2, 3, 4, 7, 8], [8], [2, 3, 4]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5110


open D5110
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5110
namespace Bench.D5119
namespace D5119
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 15), (1, 20), (2, 3), (2, 15), (2, 16), (3, 4), (3, 16), (4, 5), (4, 12), (4, 16), (4, 17), (5, 6), (5, 17), (5, 21), (6, 7), (6, 21), (7, 8), (7, 18), (7, 21), (8, 9), (8, 18), (9, 10), (9, 12), (9, 13), (9, 18), (10, 11), (10, 13), (10, 19), (11, 19), (11, 20), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 19), (14, 15), (14, 19), (14, 20), (15, 16), (15, 20), (17, 18), (17, 21), (18, 21), (19, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [30, 31, 41], [[30, 31, 41]]⟩,
  ⟨[(1, 2)], 1, [29, 32], [[29, 31, 32]]⟩,
  ⟨[], 1, [33, 50], [[32, 33, 50]]⟩,
  ⟨[(1, 3)], 2, [40, 44], [[40, 41, 43], [43, 44, 50]]⟩,
  ⟨[(3, 4)], 1, [34, 35], [[34, 35, 40]]⟩,
  ⟨[(3, 4)], 2, [36, 46], [[35, 36, 42], [42, 44, 46]]⟩,
  ⟨[(1, 5)], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(1, 4)], 2, [0, 4], [[4, 5, 46], [0, 2, 5]]⟩,
  ⟨[(0, 4), (3, 5)], 2, [25, 26], [[25, 27, 30], [26, 27, 34]]⟩,
  ⟨[(1, 5)], 1, [37, 45], [[36, 37, 45]]⟩,
  ⟨[(3, 5)], 2, [3, 8], [[7, 8, 45], [3, 4, 7]]⟩,
  ⟨[(3, 6)], 1, [12, 13], [[12, 13, 37]]⟩,
  ⟨[(6, 7)], 1, [14, 38], [[12, 14, 38]]⟩,
  ⟨[(1, 7)], 2, [28, 47], [[38, 39, 47], [26, 28, 39]]⟩,
  ⟨[(3, 7), (6, 8)], 2, [6, 9], [[9, 10, 13], [6, 8, 10]]⟩,
  ⟨[(3, 8)], 1, [23, 24], [[23, 24, 28]]⟩,
  ⟨[], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[(6, 9)], 2, [22, 48], [[21, 22, 49], [47, 48, 49]]⟩,
  ⟨[(1, 9)], 2, [11, 17], [[11, 14, 16], [16, 17, 48]]⟩,
  ⟨[(1, 9)], 2, [15, 18], [[15, 17, 19], [18, 19, 22]]⟩,
  ⟨[(1, 5), (2, 7), (4, 5), (5, 9), (6, 10), (7, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 143952457, 34359743049, 17, 265, 16969, 2394697, 2190772809, 4, 133705],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [20], [], [15], [], [], [9], [], [], [8, 9], [], [], [2], [], [], [0], [], [], [0, 1], [], [6], [], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12], [], [6, 7], [], [17], [], [28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 18], [], [8, 9, 13, 14, 15, 16], [8, 9, 13], [12], [0, 1, 2, 3, 4, 5, 10, 12], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 18, 24], [17, 29], [8, 9, 13, 14, 15, 16, 22], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 17, 18, 24, 25, 29], [8, 9, 13, 14, 15, 16, 19, 20, 22, 23], [14, 15], [19, 20], [0, 1, 2, 3, 4, 5], [2, 3], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5119


open D5119
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5119
namespace Bench.D5120
namespace D5120
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 16), (1, 20), (2, 3), (2, 16), (3, 4), (3, 12), (3, 15), (3, 16), (4, 5), (4, 15), (5, 6), (5, 15), (5, 19), (6, 7), (6, 19), (7, 8), (7, 13), (7, 14), (7, 19), (8, 9), (8, 13), (9, 10), (9, 12), (9, 13), (9, 18), (10, 11), (10, 18), (10, 21), (11, 20), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (14, 19), (15, 19), (16, 17), (16, 20), (17, 18), (17, 20), (17, 21), (18, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [47, 48, 50], [[47, 48, 50]]⟩,
  ⟨[(1, 2)], 1, [46, 49], [[46, 48, 49]]⟩,
  ⟨[(1, 3)], 1, [32, 33], [[32, 33, 50]]⟩,
  ⟨[(1, 3)], 2, [29, 30], [[30, 31, 49], [29, 31, 33]]⟩,
  ⟨[(1, 4)], 1, [2], [[1, 2, 32]]⟩,
  ⟨[(0, 4)], 1, [44, 45], [[44, 45, 47]]⟩,
  ⟨[(0, 4)], 2, [0, 4], [[4, 5, 45], [0, 2, 5]]⟩,
  ⟨[(2, 5)], 1, [38, 39], [[38, 39, 46]]⟩,
  ⟨[(1, 5)], 2, [25, 26], [[26, 28, 39], [25, 28, 30]]⟩,
  ⟨[(0, 5), (1, 6)], 2, [37], [[37, 38, 44]]⟩,
  ⟨[], 1, [9, 11], [[9, 11, 37]]⟩,
  ⟨[(5, 6)], 1, [10, 36], [[9, 10, 36]]⟩,
  ⟨[], 1, [35, 41], [[35, 36, 41]]⟩,
  ⟨[(1, 8)], 2, [27, 40], [[34, 35, 40], [26, 27, 34]]⟩,
  ⟨[(1, 8)], 1, [42, 43], [[41, 42, 43]]⟩,
  ⟨[(1, 9)], 2, [20, 22], [[21, 22, 42], [20, 21, 40]]⟩,
  ⟨[(2, 8), (5, 9)], 2, [3, 6], [[6, 7, 11], [3, 4, 7]]⟩,
  ⟨[(5, 9)], 1, [17, 18], [[17, 18, 22]]⟩,
  ⟨[(1, 9)], 2, [14, 15], [[14, 16, 18], [15, 16, 43]]⟩,
  ⟨[(2, 9), (7, 10)], 2, [19, 23], [[19, 20, 24], [23, 24, 27]]⟩,
  ⟨[(6, 9), (7, 10)], 2, [8, 12], [[8, 10, 13], [12, 13, 15]]⟩,
  ⟨[(0, 4), (1, 8), (2, 5), (3, 9), (4, 10), (6, 8), (7, 8), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 1200457, 2249033, 1097, 17, 274877907529, 277500233, 69961, 4, 2190102857],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [22], [], [8], [], [], [], [7, 8], [], [0], [], [0, 1], [], [], [4], [], [], [], [4, 6], [], [2], [], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15], [2, 3], [], [], [19], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29], [26], [0, 1, 4, 5, 6, 9, 10, 11, 12, 14, 15], [0, 1, 4, 5, 6, 9, 11, 14, 15], [15], [7, 8, 16], [], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 18], [10], [0, 1, 4, 5, 6, 9, 11], [4, 6, 9], [0, 1, 5], [7, 8, 16, 17], [21, 22], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 18, 20], [7, 8, 16, 17, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 25, 28], [19, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 28, 29]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5120


open D5120
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5120
namespace Bench.D5121
namespace D5121
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 20), (1, 2), (1, 16), (1, 20), (2, 3), (2, 15), (2, 16), (3, 4), (3, 15), (4, 5), (4, 12), (4, 14), (4, 15), (5, 6), (5, 14), (5, 19), (6, 7), (6, 19), (7, 8), (7, 13), (7, 19), (8, 9), (8, 12), (8, 13), (8, 18), (9, 10), (9, 18), (10, 11), (10, 18), (10, 21), (11, 20), (11, 21), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (13, 19), (14, 19), (15, 16), (16, 17), (16, 20), (17, 18), (17, 20), (17, 21), (18, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[], 1, [33, 50], [[32, 33, 50]]⟩,
  ⟨[], 1, [47, 48], [[47, 48, 50]]⟩,
  ⟨[(2, 3)], 1, [44, 45], [[44, 45, 47]]⟩,
  ⟨[(0, 3)], 2, [0, 4], [[4, 5, 45], [0, 2, 5]]⟩,
  ⟨[], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[(0, 5)], 1, [37, 38], [[37, 38, 44]]⟩,
  ⟨[(0, 6)], 2, [7, 36], [[36, 37, 43], [7, 8, 43]]⟩,
  ⟨[], 1, [12, 14], [[12, 14, 36]]⟩,
  ⟨[(5, 6)], 2, [6, 9], [[9, 10, 14], [6, 7, 10]]⟩,
  ⟨[(0, 6), (2, 7)], 2, [39, 49], [[38, 39, 46], [46, 48, 49]]⟩,
  ⟨[(1, 6)], 2, [29, 30], [[29, 31, 33], [30, 31, 49]]⟩,
  ⟨[(5, 7)], 1, [13, 35], [[12, 13, 35]]⟩,
  ⟨[], 1, [34, 40], [[34, 35, 40]]⟩,
  ⟨[(1, 9)], 2, [25, 26], [[24, 25, 34], [24, 26, 39]]⟩,
  ⟨[(5, 8)], 2, [23, 27], [[23, 26, 28], [27, 28, 30]]⟩,
  ⟨[(1, 9)], 1, [41, 42], [[40, 41, 42]]⟩,
  ⟨[(5, 10)], 2, [20, 22], [[21, 22, 41], [20, 21, 25]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 22]]⟩,
  ⟨[(5, 10)], 2, [15, 16], [[15, 17, 19], [16, 17, 42]]⟩,
  ⟨[(7, 10)], 2, [11], [[11, 13, 16]]⟩,
  ⟨[(0, 3), (1, 4), (2, 3), (4, 10), (5, 7), (6, 7), (7, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 2394697, 8777, 137, 17, 274877911625, 68454985, 133705, 4, 2291436105],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [25], [], [], [23], [], [18], [], [], [], [17, 18], [], [0], [], [], [1], [], [], [1, 3], [], [0, 1, 2, 3, 4, 5, 6, 9, 11, 12], [5], [], [], [7], [], [7, 8], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [13], [0, 1, 2, 3, 4, 6, 11, 12], [12], [17, 18, 19], [17, 18, 19, 20, 21, 23], [], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12], [0, 1, 2, 3, 4, 6], [1, 3, 4], [0, 2], [21, 23], [17, 18, 19, 20, 21, 22, 23], [24, 25], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 15], [17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16], [7, 8, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5121


open D5121
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5121
namespace Bench.D5122
namespace D5122
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 14), (0, 17), (0, 20), (1, 2), (1, 14), (2, 3), (2, 12), (2, 14), (2, 21), (3, 4), (3, 13), (3, 21), (4, 5), (4, 13), (5, 6), (5, 13), (5, 19), (6, 7), (6, 12), (6, 16), (6, 19), (7, 8), (7, 16), (8, 9), (8, 16), (8, 18), (9, 10), (9, 18), (10, 11), (10, 17), (10, 18), (11, 17), (12, 14), (12, 15), (12, 16), (12, 19), (12, 20), (12, 21), (13, 19), (13, 21), (14, 20), (15, 16), (15, 17), (15, 18), (15, 20), (16, 18), (17, 18), (17, 20), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [43, 45, 47], [[43, 45, 47]]⟩,
  ⟨[(0, 2)], 1, [35, 36], [[35, 36, 43]]⟩,
  ⟨[(1, 3)], 1, [44, 48], [[44, 45, 48]]⟩,
  ⟨[(2, 4)], 2, [38, 49], [[35, 38, 46], [44, 46, 49]]⟩,
  ⟨[(1, 4)], 1, [20, 21], [[20, 21, 36]]⟩,
  ⟨[], 1, [19, 24], [[19, 21, 24]]⟩,
  ⟨[(0, 5)], 2, [23, 27], [[23, 24, 26], [26, 27, 47]]⟩,
  ⟨[(1, 6)], 1, [3, 4], [[3, 4, 49]]⟩,
  ⟨[(6, 7)], 1, [33], [[1, 3, 33]]⟩,
  ⟨[(2, 6)], 2, [30, 32], [[31, 32, 48], [30, 31, 33]]⟩,
  ⟨[(2, 6), (3, 7)], 2, [2, 34], [[2, 4, 42], [34, 38, 42]]⟩,
  ⟨[(1, 6), (3, 7)], 2, [25, 28], [[28, 29, 32], [25, 27, 29]]⟩,
  ⟨[(3, 7)], 1, [8, 9], [[8, 9, 34]]⟩,
  ⟨[(1, 7)], 2, [0, 5], [[0, 2, 6], [5, 6, 9]]⟩,
  ⟨[(4, 8)], 1, [22, 37], [[20, 22, 37]]⟩,
  ⟨[(1, 8)], 2, [10, 50], [[37, 39, 50], [8, 10, 39]]⟩,
  ⟨[], 1, [40, 41], [[40, 41, 50]]⟩,
  ⟨[(8, 9)], 2, [7, 12], [[12, 13, 41], [7, 10, 13]]⟩,
  ⟨[(1, 9), (8, 10)], 2, [16, 17], [[17, 18, 40], [16, 18, 22]]⟩,
  ⟨[(8, 9)], 2, [11, 14], [[14, 15, 17], [11, 12, 15]]⟩,
  ⟨[(0, 7), (1, 4), (2, 4), (3, 9), (4, 10), (5, 8), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[289, 4257, 4, 34359738657, 2181281, 8, 143214753, 280737, 16, 1057],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [10], [], [], [10, 11], [], [], [], [5], [], [1], [], [0, 1], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [], [3], [], [23], [], [21, 23], [], [], [14], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [10, 11, 12], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 24], [0, 1, 2, 4, 5, 6, 7, 8], [10, 11, 12, 15, 16], [8], [0, 1, 2], [4, 5], [15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 24, 28], [10, 11, 12, 15, 16, 20, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 21, 22, 23, 24, 28, 29], [10, 11, 12, 15, 16, 25], [21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [20], [0, 1, 2, 4, 5, 6]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5122


open D5122
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5122
namespace Bench.D5123
namespace D5123
noncomputable def patch : Patch := ⟨12, 10, [(0, 1), (0, 11), (0, 19), (1, 2), (1, 13), (1, 14), (1, 19), (2, 3), (2, 13), (3, 4), (3, 12), (3, 13), (3, 18), (4, 5), (4, 18), (5, 6), (5, 18), (5, 21), (6, 7), (6, 21), (7, 8), (7, 20), (7, 21), (8, 9), (8, 16), (8, 20), (9, 10), (9, 12), (9, 15), (9, 16), (10, 11), (10, 15), (11, 15), (11, 19), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (13, 14), (14, 15), (14, 19), (15, 19), (16, 17), (16, 20), (17, 18), (17, 20), (17, 21), (18, 21), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 33], [[1, 2, 33]]⟩,
  ⟨[], 1, [32, 43], [[32, 33, 43]]⟩,
  ⟨[], 1, [41, 42], [[41, 42, 43]]⟩,
  ⟨[(0, 2)], 2, [0, 5], [[5, 6, 42], [0, 2, 6]]⟩,
  ⟨[(0, 3)], 1, [35, 36], [[35, 36, 41]]⟩,
  ⟨[], 1, [27, 28], [[27, 28, 36]]⟩,
  ⟨[(1, 4)], 2, [26, 30], [[26, 28, 31], [30, 31, 32]]⟩,
  ⟨[(0, 4), (3, 5)], 2, [4, 34], [[34, 35, 40], [4, 5, 40]]⟩,
  ⟨[(1, 5)], 1, [29, 37], [[27, 29, 37]]⟩,
  ⟨[], 1, [38, 44], [[37, 38, 44]]⟩,
  ⟨[(6, 7)], 1, [39, 46], [[38, 39, 46]]⟩,
  ⟨[(1, 8)], 2, [11, 12], [[10, 12, 39], [10, 11, 34]]⟩,
  ⟨[(1, 8)], 1, [48, 49], [[46, 48, 49]]⟩,
  ⟨[(6, 9)], 2, [45, 50], [[47, 48, 50], [44, 45, 47]]⟩,
  ⟨[(5, 9)], 2, [23, 25], [[23, 24, 29], [24, 25, 45]]⟩,
  ⟨[(5, 8)], 2, [20, 22], [[21, 22, 50], [20, 21, 25]]⟩,
  ⟨[(4, 8), (7, 9)], 2, [3, 7], [[7, 8, 11], [3, 4, 8]]⟩,
  ⟨[(1, 9)], 1, [9, 14], [[9, 12, 14]]⟩,
  ⟨[(6, 9)], 2, [13, 17], [[13, 14, 16], [16, 17, 49]]⟩,
  ⟨[(7, 9)], 2, [15, 18], [[15, 17, 19], [18, 19, 22]]⟩,
  ⟨[(0, 2), (1, 8), (2, 8), (3, 6), (4, 7), (5, 9), (6, 10), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1161, 17, 33, 278176393, 18129545, 274877908105, 4233, 4, 2400905, 139913],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [], [], [], [], [26], [], [6], [], [], [5, 6], [], [], [4], [], [2, 4], [], [], [0], [], [], [0, 1], [], [], [8], [], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18], [], [9], [], [21], [21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [5, 6, 15], [5, 6, 15, 19, 20], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 23], [0, 1, 2, 3, 4, 7, 8, 10, 11, 12, 13, 14, 16, 17], [], [14], [20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24], [25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 7, 8, 10, 11, 12, 13, 14, 16], [8, 10], [14, 16], [0, 1, 2, 3, 4, 7, 11, 13, 14, 16], [2, 3, 4, 13, 14, 16], [2, 3, 4], [0, 1, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5123


open D5123
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D5123
noncomputable def D5108seed1_0 := weave 18 Bench.D5108.init Bench.D5109.init
noncomputable def D5108seed1_1 := weave 18 Bench.D5110.init Bench.D5119.init
noncomputable def D5108seed1_2 := weave 18 Bench.D5120.init Bench.D5121.init
noncomputable def D5108seed1_3 := weave 18 Bench.D5122.init Bench.D5123.init
noncomputable def D5108seed2_0 := weave 19 D5108seed1_0 D5108seed1_1
noncomputable def D5108seed2_1 := weave 19 D5108seed1_2 D5108seed1_3
noncomputable def D5108seed3_0 := weave 20 D5108seed2_0 D5108seed2_1
theorem D5108v0 : Verified Wide12x3.dims Wide12x3.wires D5108seed3_0 0 D5108seed3_0 := start _ _ _
theorem D5108ck8 : checkChunk Wide12x3.dims Wide12x3.wires (validMask Wide12x3.dims) 8 D5108seed3_0 = true := by decide +kernel
theorem D5108v8 : Verified Wide12x3.dims Wide12x3.wires D5108seed3_0 8 (validMask Wide12x3.dims) := chunk_verified (n:=8) Wide12x3.good Wide12x3.perm D5108v0 D5108ck8
theorem D5108split3_0 : Full Wide12x2.dims Wide12x2.wires D5108seed2_0 8 ∧ Full Wide12x2.dims Wide12x2.wires D5108seed2_1 8 :=
  split_batch (n:=20) Wide12x2.good Wide12x3.good Wide12x3.mapped rfl D5108v8
theorem D5108split2_0 : Full Wide12x1.dims Wide12x1.wires D5108seed1_0 8 ∧ Full Wide12x1.dims Wide12x1.wires D5108seed1_1 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D5108split3_0.1
theorem D5108split2_1 : Full Wide12x1.dims Wide12x1.wires D5108seed1_2 8 ∧ Full Wide12x1.dims Wide12x1.wires D5108seed1_3 8 :=
  split_batch (n:=19) Wide12x1.good Wide12x2.good Wide12x2.mapped rfl D5108split3_0.2
theorem D5108split1_0 : Full gs net Bench.D5108.init 8 ∧ Full gs net Bench.D5109.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5108split2_0.1
theorem D5108split1_1 : Full gs net Bench.D5110.init 8 ∧ Full gs net Bench.D5119.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5108split2_0.2
theorem D5108split1_2 : Full gs net Bench.D5120.init 8 ∧ Full gs net Bench.D5121.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5108split2_1.1
theorem D5108split1_3 : Full gs net Bench.D5122.init 8 ∧ Full gs net Bench.D5123.init 8 :=
  split_batch (n:=18) routing.layout Wide12x1.good Wide12x1.mapped rfl D5108split2_1.2
theorem Bench.D5108.result : Certified Bench.D5108.D5108.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5108.program_ok routing D5108split1_0.1
#print axioms Bench.D5108.result
theorem Bench.D5109.result : Certified Bench.D5109.D5109.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5109.program_ok routing D5108split1_0.2
#print axioms Bench.D5109.result
theorem Bench.D5110.result : Certified Bench.D5110.D5110.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5110.program_ok routing D5108split1_1.1
#print axioms Bench.D5110.result
theorem Bench.D5119.result : Certified Bench.D5119.D5119.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5119.program_ok routing D5108split1_1.2
#print axioms Bench.D5119.result
theorem Bench.D5120.result : Certified Bench.D5120.D5120.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5120.program_ok routing D5108split1_2.1
#print axioms Bench.D5120.result
theorem Bench.D5121.result : Certified Bench.D5121.D5121.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5121.program_ok routing D5108split1_2.2
#print axioms Bench.D5121.result
theorem Bench.D5122.result : Certified Bench.D5122.D5122.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5122.program_ok routing D5108split1_3.1
#print axioms Bench.D5122.result
theorem Bench.D5123.result : Certified Bench.D5123.D5123.patch 8 :=
  DFlat.Cache.certify LocalDB.valid Bench.D5123.program_ok routing D5108split1_3.2
#print axioms Bench.D5123.result
